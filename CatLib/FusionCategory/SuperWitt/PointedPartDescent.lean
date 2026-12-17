/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:35:19 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.TannakianAlternative
public import CatLib.FusionCategory.SuperWitt.PointedFactorization
public import CatLib.FusionCategory.Pointed.InvertibleSubcategory

/-! # Splitting the pointed part in the proof of EGNO 9.15.6 -/

@[expose] public section
noncomputable section
namespace CatLib.SuperCenter
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
  (s : SuperCenter ℂ C)

include s in
/-- An invertible simple outside sVec either yields a Tannakian subcategory,
or splits off a nontrivial nondegenerate subcategory of the pointed part. -/
theorem pointedPart_alternative (i : SimpleClass C) (inv : IsTensorInvertible i.rep)
    (outside : ¬ ∀ Y, Centralizes i.rep Y) :
    HasNontrivialTannakianSubcategory ℂ C ∨
      ∃ D : ClosedSimpleClasses ℂ C, 1 < D.fpDim ∧ IsMugerNondegenerate D.Category ∧
        ∀ l, D.mem l → IsTensorInvertible l.rep := by
  let B := ClosedSimpleClasses.invertibles ℂ C
  let I := FusionImage.classes ℂ s.F s.ff
  let := SimpleClass.fintype ℂ (SVec ℂ)
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  have le : I ≤ B := by
    intro j hj
    rcases s.simple_iso_unit_or_odd j.rep ((s.transparent _).mp hj) with unit | odd
    · exact isTensorInvertible_unit.of_iso unit.some.symm
    · exact ((SVec.oddLine_invertible ℂ).map s.F).of_iso odd.some.symm
  have inc : s.F.essImage ≤ B.property := fun X h =>
    (ClosedSimpleClasses.property_le_iff I B).mpr le X ((FusionImage.property ℂ s.F s.ff X).mpr h)
  have big : 2 < B.fpDim := by
    have b := ClosedSimpleClasses.strictMono_fpDim (lt_of_le_of_ne le (by
      intro eq
      exact outside ((s.transparent _).mp (show I.mem i from eq ▸ inv))))
    rwa [show I.fpDim = _ from FusionImage.fpDim ℂ s.F s.ff,SVec.globalFPDim] at b
  let := BraidedFusionCategory.ofExisting ℂ B.Category
  let := SimpleClass.fintype ℂ B.Category
  rcases s.restrict_or_tannakian B inc with slight | tan
  · right
    obtain ⟨t⟩ := (show Nonempty (SuperCenter ℂ B.Category) from slight)
    have pt := ClosedSimpleClasses.invertibles_pointed ℂ C
    obtain ⟨χ,odd⟩ := t.exists_sign pt
    let S := evenClasses (k := ℂ) pt χ
    have nd := t.even_nondegenerate pt χ odd
    have center : S.centralizer = FusionImage.classes ℂ t.F t.ff := by
      apply SetLike.ext
      intro l
      change (∀ W, S.property W → Centralizes l.rep W) ↔ t.F.essImage l.rep
      rw [t.even_centralizer_test pt χ odd]
      exact ⟨fun h V => (h V.obj V.property).symm,fun h W hW => (h ⟨W,hW⟩).symm⟩
    have dim := S.fpDim_mul_centralizer_of_nondegenerate nd
    rw [center,FusionImage.fpDim,SVec.globalFPDim] at dim
    let := BraidedFusionCategory.ofExisting ℂ S.Category
    let := SimpleClass.fintype ℂ S.Category
    let F := S.property.ι ⋙ B.property.ι
    let ff := S.property.fullyFaithfulι.comp B.property.fullyFaithfulι
    let D := FusionImage.classes ℂ F ff
    refine ⟨D,?_,FusionImage.nondegenerate_image ℂ F ff nd,?_⟩
    · rw [show D.fpDim = _ from FusionImage.fpDim ℂ F ff]
      change 1 < S.fpDim
      change 2 < fusionGlobalFPDim (C := B.Category) ℂ at big
      linarith
    · intro l hl
      obtain ⟨X,⟨e⟩⟩ := (show F.essImage l.rep from hl)
      exact (B.simple_rep l).mp (B.property.prop_of_iso e X.obj.property)
  · exact Or.inl tan

end CatLib.SuperCenter
