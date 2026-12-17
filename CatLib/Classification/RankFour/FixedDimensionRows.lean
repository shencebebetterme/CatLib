/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:00:16 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.FixedCharacterCodegrees
public import CatLib.Classification.RankFour.PerronField

/-! # The two dimension rows and their common quadratic field -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory SelfDualSphericalization FusionCenter IntermediateField
open scoped Classical IntermediateField
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- The fixed signed and ordinary tables carry the genuine signed dimensions
and Frobenius–Perron dimensions on their two noninvertible coordinates. -/
theorem fixed_dimension_rows (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0 = fusionUnitClass ℂ) {s : ℤ} (sg : s=1 ∨ s= -1)
    (gen : positiveLiftDimension sd (e 1) = (s:ℂ)) {S O : FixedQuotient}
    (st : signedTensor sd e = S.tensor s) (ot : ordinaryTensor e = O.tensor 1) :
    let a i := positiveLiftDimension sd (e i)
    let d i := (fusionFPDim ℂ (e i).rep : ℂ)
    S.Character (a 2) (a 3) ∧ O.Character (d 2) (d 3) ∧
      2+a 2^2+a 3^2=signedSquaredDimension sd ∧
      2+d 2^2+d 3^2=(fusionGlobalFPDim (C := C) ℂ : ℂ) := by
  intro a d
  let H := dimensionCharacters sd
  let v i := H.ordinary (e i)
  have dim : (categoryTable ℂ e).DimensionCharacter v := ⟨fun i => H.positive _,fun i j =>
    (H.ordinary_product (e i) (e j)).trans (e.sum_comp _).symm⟩
  have val i : d i = (v i:ℂ) := congrArg Complex.ofReal ((categoryTable_fpDim ℂ e i).symm.trans (dim.fpDim_eq i))
  have au : a 0=1 := by change positiveLiftDimension sd (e 0)=1;rw [hu,positiveLiftDimension_unit]
  change a 1=(s:ℂ) at gen
  have du : d 0=1 := by rw [val]; change (H.ordinary (e 0):ℂ)=1;rw [hu,H.ordinary_unit,Complex.ofReal_one]
  have prod (i j) : d i*d j = ∑ k, (O.tensor 1 i j k:ℂ)*d k := by
    rw [←ot]; simp only [val,ordinaryTensor,Int.cast_natCast]
    exact_mod_cast dim.map_mul i j
  have g := prod 1 2
  simp [FixedQuotient.tensor,selfDualTable,Fin.sum_univ_four,Matrix.cons_val] at g
  have d2 : d 2 ≠ 0 := by rw [val]; exact_mod_cast (H.positive (e 2)).ne'
  have g1 : d 1=1 := mul_right_cancel₀ d2 (by simpa using g)
  refine ⟨S.character_of_tensor sg au gen (fun i j => ?_),O.character_of_tensor (s:=1) (Or.inl rfl) du
    (by simpa using g1) prod,?_,?_⟩
  · rw [←st]
    exact (positiveLiftDimension_mul sd (e i) (e j)).trans (e.sum_comp _).symm
  · rw [signedSquaredDimension,←e.sum_comp];change _=∑ i, a i^2
    rw [Fin.sum_univ_four,au,gen];rcases sg with rfl|rfl <;> norm_num
  · rw [H.global,←e.sum_comp,Complex.ofReal_sum]
    change _ = ∑ i, (((v i)^2:ℝ):ℂ)
    simp only [Complex.ofReal_pow,← val,Fin.sum_univ_four,du,g1]
    ring

/-- With a nonunit invertible and no spherical structure, the signed field is
quadratic and the global Frobenius–Perron dimension is irrational. -/
theorem nonspherical_fixed_quadratic_field (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0=fusionUnitClass ℂ) (inv : IsTensorInvertible (e 1).rep) (ns : ¬ AdmitsSphericalStructure C)
    {O : FixedQuotient} {x y : ℂ} (row : O.Character x y) (mass : 2+x^2+y^2=(fusionGlobalFPDim (C := C) ℂ:ℂ)) :
    (¬∃ q : ℚ, (q:ℂ)=(fusionGlobalFPDim (C := C) ℂ:ℂ)) ∧ Module.finrank ℚ (signedDimensionField sd)=2 := by
  let D := fusionGlobalFPDim (C := C) ℂ
  let K := signedDimensionField sd
  have irr : ¬∃ q : ℚ, (q:ℂ)=(D:ℂ) := by
    rintro ⟨q,eq⟩
    have int : IsIntegral ℤ (D:ℂ) := mass ▸ ((isIntegral_natCast (R:=ℤ) (B:=ℂ) 2).add ((FixedQuotient.x_integral row).pow 2)).add
      ((FixedQuotient.x_integral (row.swap O)).pow 2)
    rw [←eq] at int
    obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp
      ((isIntegral_algebraMap_iff (A := ℚ) (B := ℂ)).mp int)
    change (z:ℚ)=q at hz
    exact ns (spherical_of_weaklyIntegral sd ⟨z,Complex.ofReal_injective (by
      rw [←eq,←hz];norm_cast)⟩)
  refine ⟨irr,?_⟩
  have lo : 0<Module.finrank ℚ K := by let := (signedDimensionField_finite sd).1; exact Module.finrank_pos
  have hi : Module.finrank ℚ K < 3 := by
    by_contra! h
    exact ns (spherical_of_invertible_of_signed_degree_ge_three sd e hu inv h)
  have ne : Module.finrank ℚ K ≠ 1 := by
    intro one
    have inside : (D:ℂ) ∈ K := perron_mem_signedDimensionField sd
    rw [IntermediateField.finrank_eq_one_iff.mp one,IntermediateField.mem_bot] at inside
    exact irr inside
  change Module.finrank ℚ K=2
  omega

end CatLib.RankFour
