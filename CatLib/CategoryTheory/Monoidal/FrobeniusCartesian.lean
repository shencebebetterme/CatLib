/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 07:13:54 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.FrobeniusPairing
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Frobenius functors into cartesian monoidal categories -/

@[expose] public section
namespace CatLib.IsFrobeniusMonoidal
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open CartesianMonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
    [CartesianMonoidalCategory D] (F : C ⥤ D) [F.LaxMonoidal] [F.OplaxMonoidal]
    [IsFrobeniusMonoidal F]

/-- Evaluate the two mixed laws with the middle factor equal to the
source unit. The first one determines the first projection and the
second one determines the second projection. -/
theorem cartesian_product (X Y : C) :
    μ F X Y ≫ δ F X Y = 𝟙 (F.obj X ⊗ F.obj Y) := by
  apply CartesianMonoidalCategory.hom_ext
  · have h := map_whiskerRight_whiskerLeft F (ρ_ X).inv (λ_ Y).hom
    rw [show (ρ_ X).inv ▷ Y ≫ (α_ X (𝟙_ C) Y).hom ≫ X ◁ (λ_ Y).hom =
      𝟙 (X ⊗ Y) by monoidal,CategoryTheory.Functor.map_id,Category.id_comp] at h
    have t : δ F X (𝟙_ C) ≫ fst _ _ = F.map (ρ_ X).hom := by
      rw [← Functor.OplaxMonoidal.right_unitality_hom,CartesianMonoidalCategory.rightUnitor_hom,
        whiskerLeft_fst]
    rw [← h,Category.assoc,Category.assoc,whiskerLeft_fst,associator_hom_fst,
      whiskerRight_fst_assoc,Category.assoc,t,← CategoryTheory.Functor.map_comp,
      Iso.inv_hom_id,CategoryTheory.Functor.map_id,Category.comp_id,Category.id_comp]
  · have h := map_whiskerLeft_whiskerRight F (λ_ Y).inv (ρ_ X).hom
    rw [show X ◁ (λ_ Y).inv ≫ (α_ X (𝟙_ C) Y).inv ≫ (ρ_ X).hom ▷ Y =
      𝟙 (X ⊗ Y) by monoidal,CategoryTheory.Functor.map_id,Category.id_comp] at h
    have t : δ F (𝟙_ C) Y ≫ snd _ _ = F.map (λ_ Y).hom := by
      rw [← Functor.OplaxMonoidal.left_unitality_hom,CartesianMonoidalCategory.leftUnitor_hom,
        whiskerRight_snd]
    rw [← h,Category.assoc,Category.assoc,whiskerRight_snd,associator_inv_snd,
      whiskerLeft_snd_assoc,Category.assoc,t,← CategoryTheory.Functor.map_comp,
      Iso.inv_hom_id,CategoryTheory.Functor.map_id,Category.comp_id,Category.id_comp]

/-- Separable Frobenius functors into a cartesian category have invertible
tensor comparisons. In particular they cannot weaken an isomorphism. -/
def cartesianIso [IsSeparableFrobenius F] (X Y : C) :
    F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y) :=
  ⟨μ F X Y,δ F X Y,cartesian_product F X Y,IsSeparableFrobenius.separable X Y⟩

end CatLib.IsFrobeniusMonoidal
