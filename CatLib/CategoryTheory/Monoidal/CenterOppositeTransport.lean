/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 16:15:59 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.CenterPseudofunctor
public import CatLib.CategoryTheory.Monoidal.CenterOpposite
public import CatLib.CategoryTheory.Monoidal.ReverseFunctor
public import CatLib.CategoryTheory.Monoidal.Isomorphic

/-! # Moving the tensor reversal through a center equivalence -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory MonoidalOpposite RelativeCenter
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable {B D : Type*} [Category* B] [Category* D] [MonoidalCategory B] [MonoidalCategory D]
  (P : B ≌ Dᴹᵒᵖ) [P.functor.Monoidal]
set_option quotPrecheck false
local notation "Q" => ((reversedEquivalence P).trans (mopMopEquivalence D)).functor
local notation "O" => CenterOpposite.functor B
local notation "T" => CenterOpposite.functor D
local notation "J" => ((O) ⋙ mapEquivalence (Q)) ⋙ (T)
set_option backward.isDefEq.respectTransparency false

theorem opposite_crossing (Z : Center B) (Y : B) :
    ((((mapEquivalence (Q)).obj ((O).obj Z)).2.β ((Q).obj (mop Y))).inv) =
      ((((mapEquivalence P.functor).obj Z).2.β (P.functor.obj Y)).hom).unmop := by
  apply (cancel_epi ((((mapEquivalence (Q)).obj ((O).obj Z)).2.β ((Q).obj (mop Y))).hom)).mp
  rw [Iso.hom_inv_id,mapEquivalence_crossing,mapEquivalence_crossing]
  change 𝟙 _ = ((𝟙 _ ≫ (μ P.functor Y Z.1).unmop) ≫
    (P.functor.map (Z.2.β Y).inv).unmop ≫ (δ P.functor Z.1 Y).unmop ≫ 𝟙 _) ≫ _
  rw [Category.id_comp,Category.comp_id]
  change 𝟙 _ = ((μ P.functor Y Z.1 ≫ P.functor.map (Z.2.β Y).inv ≫
    δ P.functor Z.1 Y) ≫ (μ P.functor Z.1 Y ≫ P.functor.map (Z.2.β Y).hom ≫
    δ P.functor Y Z.1)).unmop
  simp

def opposite_comparison : (J) ≅ mapEquivalence P.functor :=
  NatIso.ofComponents (fun Z => Center.isoMk ⟨𝟙 _,
    comm_of_image P.functor (X := (J).obj Z) (Y := (mapEquivalence P.functor).obj Z)
      (𝟙 _) (fun Y => by
        rw [id_whiskerRight,whiskerLeft_id,Category.id_comp,Category.comp_id]
        exact Quiver.Hom.unmop_inj (opposite_crossing P Z Y).symm)⟩)
      (fun f => Center.ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm))


theorem opposite_tensor (X Y : Center B) :
    (μ (J) X Y).f = μ P.functor X.1 Y.1 := by
  apply Quiver.Hom.unmop_inj
  change (μ (T) ((mapEquivalence (Q)).obj ((O).obj X)) ((mapEquivalence (Q)).obj ((O).obj Y))).f.unmop ≫
    (𝟙 _ ≫ (𝟙 _ ≫ (μ P.functor Y.1 X.1).unmop)) ≫
    (P.functor.map (μ (O) X Y).f.unmop).unmop = _
  rw [CenterOpposite.μ_unmop,CenterOpposite.μ_unmop,Category.id_comp,Category.id_comp]
  erw [opposite_crossing P X Y.1,mapEquivalence_crossing]
  change ((μ P.functor X.1 Y.1 ≫ P.functor.map (X.2.β Y.1).hom ≫ δ P.functor Y.1 X.1) ≫
    μ P.functor Y.1 X.1 ≫ P.functor.map (X.2.β Y.1).inv).unmop = _
  simp

theorem opposite_transport : MonoidallyIsomorphic (J) (mapEquivalence P.functor) := by
  refine ⟨opposite_comparison P,⟨?_,fun X Y => ?_⟩⟩
  · apply Center.ext
    apply Quiver.Hom.unmop_inj
    change (𝟙 _ ≫ (𝟙 _ ≫ 𝟙 _ ≫ (ε P.functor).unmop) ≫ (P.functor.map (𝟙 _)).unmop) ≫ 𝟙 _ = _
    change _ = (𝟙 _ ≫ (ε P.functor).unmop)
    simp
  apply Center.ext
  change (μ (J) X Y).f ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _ ≫ μ P.functor X.1 Y.1
  rw [opposite_tensor,Category.comp_id,id_tensorHom_id,Category.id_comp,Category.id_comp]

end CatLib.FusionCenter
