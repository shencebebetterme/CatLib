/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen, shence
Created: 2026-12-30 09:47:59 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.CrossingCore
public import CatLib.CategoryTheory.Monoidal.TensorCompatibility
public import CatLib.CategoryTheory.Monoidal.Isomorphic
public import CatLib.TensorCategory.Distinguished.RadfordPowerCrossing

/-! # Cancelling the tensor factor of a twisted crossing -/

@[expose] public section
noncomputable section
namespace CatLib.Radford
open CategoryTheory MonoidalCategory Category FactorTransport FactorTrees
open Functor.LaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable {B C : Type*} [Category* B] [Category* C] [MonoidalCategory B] [MonoidalCategory C]
  {F G H : B ⥤ C} {a : Tensorator F} {b : Tensorator G} {c : Tensorator H} {m : C}

/-- A comparison of tensor functors before specifying their unit maps. -/
structure TensorComparison {F G : B ⥤ C} (a : Tensorator F) (b : Tensorator G) where
  iso : F ≅ G
  tensor (X Y : B) : (a X Y).hom ≫ iso.hom.app (X ⊗ Y) =
    (iso.hom.app X ⊗ₘ iso.hom.app Y) ≫ (b X Y).hom

/-- Change the incoming functor by a tensor comparison. -/
def Crossing.changeSource (s : Crossing b c m) (t : TensorComparison a b) :
    Crossing a c m where
  iso X := whiskerRightIso (t.iso.app X) m ≪≫ s.iso X
  natural {X Y} f := by
    change F.map f ▷ m ≫ t.iso.hom.app Y ▷ m ≫ _ = (t.iso.hom.app X ▷ m ≫ _) ≫ _
    rw [← assoc, ← comp_whiskerRight, t.iso.hom.naturality, comp_whiskerRight, assoc, s.natural]
    simp only [assoc]
  tensor X Y := by
    change (a X Y).hom ▷ m ≫ t.iso.hom.app (X ⊗ Y) ▷ m ≫ _ =
      (α_ _ _ _).hom ≫ F.obj X ◁ (t.iso.hom.app Y ▷ m ≫ (s.iso Y).hom) ≫
        (α_ _ _ _).inv ≫ (t.iso.hom.app X ▷ m ≫ (s.iso X).hom) ▷ H.obj Y ≫ _
    rw [← assoc, ← comp_whiskerRight, t.tensor, comp_whiskerRight, assoc, s.tensor]
    simp only [tensorHom_def', comp_whiskerRight, whiskerLeft_comp, assoc]
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc]
    monoidal

namespace Crossing

/-- The tensor axiom expressed as a square between two crossings. -/
theorem tensor_square (s : Crossing a c m) (X Y : B) :
    Intertwines (stack (s.iso X) (s.iso Y)) (s.iso (X ⊗ Y)) (a X Y).hom (c X Y).hom := by
  unfold Intertwines
  rw [s.tensor]
  simp only [stack,FactorTrees.insert,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,
    whiskerRightIso_hom,Iso.refl_hom,whiskerLeft_id,Category.comp_id,Category.assoc]

variable [(tensorRight m).Faithful] [(tensorRight m).Full]
open Intertwines

/-- Two functors crossing the same cancellable object to the same functor agree. -/
def comparisonIso (s : Crossing a c m) (t : Crossing b c m) : F ≅ G :=
  NatIso.ofComponents (fun X => comparison (s.iso X) (t.iso X)) fun {X Y} f => by
    have p : Intertwines (s.iso X) (s.iso Y) (F.map f) (H.map f) := s.natural f
    have q : Intertwines (t.iso X) (t.iso Y) (G.map f) (H.map f) := t.natural f
    exact determined (p.comp (comparison_square _ _)) ((comparison_square _ _).comp q)
      (by rw [Category.comp_id, Category.id_comp])

theorem comparisonIso_tensor (s : Crossing a c m) (t : Crossing b c m) (X Y : B) :
    (a X Y).hom ≫ (s.comparisonIso t).hom.app (X ⊗ Y) =
      ((s.comparisonIso t).hom.app X ⊗ₘ (s.comparisonIso t).hom.app Y) ≫ (b X Y).hom := by
  exact determined
    ((s.tensor_square X Y).comp (comparison_square _ _))
    (((comparison_square (s.iso X) (t.iso X)).tensor (comparison_square (s.iso Y) (t.iso Y))).comp
      (t.tensor_square X Y))
    (by rw [id_tensorHom_id,Category.id_comp,Category.comp_id])

theorem monoidallyIsomorphic [F.Monoidal] [G.Monoidal]
    (s : Crossing (F := F) (μIso F) c m) (t : Crossing (F := G) (μIso G) c m) :
    MonoidallyIsomorphic F G :=
  ⟨s.comparisonIso t, isMonoidal_of_tensor _ (s.comparisonIso_tensor t)⟩

/-- Apply a twisted crossing ending at the identity to the image of a
strong monoidal functor. -/
def whisker {K : C ⥤ C} [K.Monoidal] (s : Crossing (F := K) (G := 𝟭 C)
    (μIso K) (μIso (𝟭 C)) m) (U : B ⥤ C) [U.Monoidal] :
    Crossing (F := U ⋙ K) (G := U) (μIso (U ⋙ K)) (μIso U) m := by
  have e : composite (μIso U) (μIso (𝟭 C)) = μIso U := by
    funext X Y
    apply Iso.ext
    change 𝟙 _ ≫ μ U X Y = μ U X Y
    rw [id_comp]
  rw [← e]
  exact s.precompose (μIso U)

end Crossing
end CatLib.Radford
