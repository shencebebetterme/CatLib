/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:12:28 +08:00
-/
module

public import CatLib.FusionRing.Grading.AdjointComponents

/-! # The kernel of the universal grading

The simple indices of degree `1` form the based adjoint subring.
This uses a basis element equal to the unit and does not require finiteness.
-/

@[expose] public section
namespace CatLib.BasedRingData

variable {ι A : Type*} [Ring A] (B : BasedRingData ι A)

/-- In the universal group, `deg i = 1` exactly on the adjoint support. -/
theorem universalDegree_eq_one_iff (hu : B.IsUnital) (i : ι) :
    B.universalGrading.degree i = 1 ↔ i ∈ B.adjointSupport Set.univ := by
  let u := hu.choose
  have h := hu.choose_spec
  have h1 : B.universalGrading.degree u = 1 := by
    have e := B.universalGrading.mul_degree u u u ((B.occurs_unit_right h u u).mpr rfl)
    exact mul_left_cancel (show B.universalGrading.degree u * B.universalGrading.degree u =
      B.universalGrading.degree u * 1 by simpa using e.symm)
  rw [← h1, B.universalDegree_eq_iff_sameComponent hu]
  constructor
  · rintro ⟨a,ha,hocc⟩
    exact (B.occurs_unit_right h a i).mp hocc ▸ ha
  · exact fun hi => ⟨i, hi, (B.occurs_unit_right h i i).mpr rfl⟩

end CatLib.BasedRingData
