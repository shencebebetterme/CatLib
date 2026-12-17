/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:21:02 +08:00
-/
module

public import CatLib.FusionCategory.Center.IdentityAutTransport
public import CatLib.CategoryTheory.Semisimple.SimpleComponentIso
public import CatLib.CategoryTheory.Semisimple.SimpleTransformations
public import CatLib.TensorCategory.Ribbon.Pairing
public import CatLib.TensorCategory.Ribbon.Closed
public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing

/-! # Balancing and dual compatibility on generators

Balancing may be tested on a list of simple representatives and
verified there through a braided tensor functor. Dual compatibility
may be checked on any pair of objects in a source category mapping
to an exact pairing in the target.
-/

@[expose] public section
noncomputable section
namespace CatLib.PairBalancing
open CategoryTheory MonoidalCategory BraidedCategory Functor.LaxMonoidal
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [BraidedCategory D]

/-- The balancing identity passes through a braided functor whenever
the specified components map to the target twist. -/
theorem balanced_map [BraidedCategory C] (F : C ⥤ D) [F.Braided]
    (a : ∀ X : C, X ⟶ X) (b : 𝟭 D ≅ 𝟭 D) (h : ∀ X, F.map (a X) = b.hom.app (F.obj X))
    (X Y : C) (ha : a (X ⊗ Y) = (doubleBraiding X Y).hom ≫ (a X ⊗ₘ a Y)) :
    b.hom.app (F.obj X ⊗ F.obj Y) = (doubleBraiding (F.obj X) (F.obj Y)).hom ≫
      (b.hom.app (F.obj X) ⊗ₘ b.hom.app (F.obj Y)) := by
  have e : μ F X Y ≫ b.hom.app (F.obj (X ⊗ Y)) =
      b.hom.app (F.obj X ⊗ F.obj Y) ≫ μ F X Y := b.hom.naturality _
  have eq := congrArg (fun f => μ F X Y ≫ F.map f) ha
  rw [F.map_comp, μ_map_doubleBraiding_assoc, ← μ_natural, h, h, h, e, ← Category.assoc] at eq
  exact (cancel_mono (μ F X Y)).mp eq

/-- Semisimplicity reduces balancing to simple pairs. -/
theorem balanced_of_simples [Abelian D] [MonoidalPreadditive D]
    (ss : ∀ X : D, IsFiniteSemisimple X) (b : 𝟭 D ≅ 𝟭 D)
    (h : ∀ i j : SimpleClass D, ∃ V W : D, Nonempty (V ≅ i.rep) ∧ Nonempty (W ≅ j.rep) ∧
      b.hom.app (V ⊗ W) = (doubleBraiding V W).hom ≫ (b.hom.app V ⊗ₘ b.hom.app W))
    (X Y : D) :
    b.hom.app (X ⊗ Y) = (doubleBraiding X Y).hom ≫ (b.hom.app X ⊗ₘ b.hom.app Y) := by
  apply Semisimple.map_ext_simple (tensorRight Y) (ss X)
  intro i f
  apply Semisimple.map_ext_simple (tensorLeft i.rep) (ss Y)
  intro j g
  change i.rep ◁ g ≫ f ▷ Y ≫ _ = i.rep ◁ g ≫ f ▷ Y ≫ _
  have n {V W : D} (s : V ⟶ W) : s ≫ b.hom.app W = b.hom.app V ≫ s := b.hom.naturality s
  obtain ⟨V,W,⟨a⟩,⟨c⟩,e⟩ := h i j
  apply (cancel_epi (a.hom ⊗ₘ c.hom)).mp
  rw [← tensorHom_def'_assoc, ← tensorHom_def'_assoc, ← Category.assoc, ← Category.assoc,
    tensorHom_comp_tensorHom, n, e]
  simp only [doubleBraiding, Iso.trans_hom, Category.assoc, braiding_naturality_assoc,
    tensorHom_comp_tensorHom, n]

section
omit [BraidedCategory D] in
private theorem twist_mate {U : D} [HasRightDual U] (f : U ⟶ U) (g : Uᘁ ⟶ Uᘁ)
    (eq : Uᘁ ◁ f ≫ ε_ U (Uᘁ) = g ▷ U ≫ ε_ U (Uᘁ)) : fᘁ = g := by
  apply (cancel_mono (λ_ _).inv).mp
  simpa using congrArg (tensorRightHomEquiv (Uᘁ) U (Uᘁ) (𝟙_ D)) eq

variable [RigidCategory D]

/-- An exact pairing testing the ribbon equation can be chosen in a
source category and mapped into the target. -/
theorem ribbonObject_map (F : C ⥤ D) [F.Monoidal] (t : BraidingTwist D)
    (a : ∀ X : C, X ⟶ X) (h : ∀ X, F.map (a X) = t.θ.hom.app (F.obj X))
    (X Y : C) [ExactPairing X Y]
    (ha : Y ◁ a X ≫ ε_ X Y = a Y ▷ X ≫ ε_ X Y) :
    t.ribbonObjects (F.obj X) := by
  let p := mapExactPairing F X Y
  let d := @HasRightDual.mk D _ _ (F.obj X) (F.obj Y) p
  apply (t.ribbonObjects_iff_pairing d).mpr
  have eq : F.obj Y ◁ t.θ.hom.app (F.obj X) ≫ p.evaluation' =
      t.θ.hom.app (F.obj Y) ▷ F.obj X ≫ p.evaluation' := by
    rw [← h,← h]
    change _ ≫ μ F Y X ≫ F.map (ε_ X Y) ≫ Functor.OplaxMonoidal.η F =
      _ ≫ μ F Y X ≫ F.map (ε_ X Y) ≫ Functor.OplaxMonoidal.η F
    rw [μ_natural_right_assoc, μ_natural_left_assoc, ← F.map_comp_assoc,
      ← F.map_comp_assoc, ha]
  exact @twist_mate D _ _ (F.obj X) d (t.θ.hom.app (F.obj X)) (t.θ.hom.app (F.obj Y)) eq

/-- Testing the ribbon condition on one representative of every simple
class suffices. -/
theorem ribbon_of_simples [Abelian D] [MonoidalPreadditive D]
    (ss : ∀ X : D, IsFiniteSemisimple X) (t : BraidingTwist D)
    (h : ∀ i : SimpleClass D, t.ribbonObjects i.rep) : t.IsRibbon := by
  intro X
  apply (t.ribbonObjects_iff X).mpr
  apply Semisimple.map_ext_simple (𝟭 D) (ss X)
  intro i f
  change f ≫ t.θ.hom.app X = f ≫ t.dualComponent X
  have n : f ≫ t.θ.hom.app X = t.θ.hom.app i.rep ≫ f := t.θ.hom.naturality f
  rw [n, t.dualComponent_natural, (t.ribbonObjects_iff i.rep).mp (h i)]

end
end CatLib.PairBalancing
