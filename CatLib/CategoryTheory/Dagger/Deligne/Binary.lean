/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 04:35:00 +08:00
-/
module

public import CatLib.CategoryTheory.Dagger.Polar.DirectSum

/-! # A normalized choice of two orthogonal summands -/
@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CStarCategory
open Limits
variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [CStarCategory C]

theorem binary_normalization (X Y : C) [HasBinaryBiproduct X Y] :
    ∃ s : X ⊞ Y ≅ X ⊞ Y,
      dagger (biprod.inl ≫ s.hom) ≫ biprod.inl ≫ s.hom +
      dagger (biprod.inr ≫ s.hom) ≫ biprod.inr ≫ s.hom = (2 : ℂ) • 𝟙 (X ⊞ Y) := by
  let i : X ⟶ X ⊞ Y := biprod.inl
  let j : Y ⟶ X ⊞ Y := biprod.inr
  let r : X ⊞ Y ⟶ X := biprod.fst
  let t : X ⊞ Y ⟶ Y := biprod.snd
  let p := r ≫ dagger r + t ≫ dagger t
  let d := dagger i ≫ i + dagger j ≫ j
  have hp : Positive p := (positive_square r).add (positive_square t)
  have hd : dagger d = d := by simp [d]
  have pd : p ≫ d = 𝟙 _ := by
    simp only [p,d,Preadditive.add_comp,Preadditive.comp_add,Category.assoc,
      ← Category.assoc (dagger _),← DaggerCategory.dagger_comp]
    simp [r,t,i,j,biprod.total]
  have dp : d ≫ p = 𝟙 _ := by
    simpa only [DaggerCategory.dagger_comp,hp.adjoint,hd,DaggerCategory.dagger_id] using
      congrArg dagger pd
  let : IsIso (p + p) := by
    refine ⟨(2 : ℂ)⁻¹ • d,?_,?_⟩
    · rw [Linear.comp_smul,Preadditive.add_comp,pd,← two_smul ℂ,inv_smul_smul₀ two_ne_zero]
    · rw [Linear.smul_comp,Preadditive.comp_add,dp,← two_smul ℂ,inv_smul_smul₀ two_ne_zero]
  let := root_iso (hp.add hp)
  let s := asIso (root (hp.add hp))
  have sq : s.hom ≫ s.hom = p + p := root_square (hp.add hp)
  have sa : dagger s.hom = s.hom := (root_positive (hp.add hp)).adjoint
  refine ⟨s,?_⟩
  simp only [DaggerCategory.dagger_comp,sa,Category.assoc,← Preadditive.comp_add]
  change s.hom ≫ (dagger i ≫ i ≫ s.hom + dagger j ≫ j ≫ s.hom) = _
  rw [← Category.assoc (dagger i),← Category.assoc (dagger j),← Preadditive.add_comp]
  apply (cancel_epi s.hom).mp
  rw [← Category.assoc,sq,← Category.assoc,Preadditive.add_comp,pd,
    Preadditive.add_comp,Category.id_comp,Linear.comp_smul,Category.comp_id,two_smul]

end CStarCategory
end CatLib
