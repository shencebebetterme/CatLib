/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:28:04 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.GaloisRibbon
public import CatLib.FusionCategory.Dimension.SphericalPerron
public import CatLib.TensorCategory.Pivotal.PivotalIntegrality
public import CatLib.Modular.PositiveTwist
public import CatLib.NumberTheory.CodegreeNorm

/-! # A single minimal polynomial detects a positive conjugate

Use the ordinary sum of simple dimensions, without squaring them.
Each image of a simple dimension is bounded in norm by its Perron
dimension. For their sum to reach the sum of the bounds, every
summand must attain its bound on the positive real ray. This detects
the signs as well as the absolute values.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionCenter Polynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable {C : Type*} [Category* C]

section Pivotal
variable [FusionCategory ℂ C] [Fintype (SimpleClass C)] (p : PivotalStructure C)
local notation "d" => fun i : SimpleClass C => pivotalDimension ℂ p (SimpleClass.rep i)
local notation "f" => fun i : SimpleClass C => (fusionFPDim ℂ (SimpleClass.rep i) : ℂ)

/-- A common automorphism takes all pivotal dimensions to their Perron
values precisely when it does so for their ordinary sum. -/
theorem map_pivotalDimension_iff_sum (σ : ℂ ≃+* ℂ) :
    (∀ i, σ (d i) = f i) ↔ σ (∑ i, d i) = ∑ i, f i := by
  constructor
  · intro h
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => h i
  · intro eq i
    have h (j : SimpleClass C) : ‖σ (d j)‖ ≤ fusionFPDim ℂ j.rep :=
      norm_galois_pivotalDimension_le p σ.toRatAlgEquiv j
    have sum := congrArg Complex.re eq
    simp only [map_sum,Complex.re_sum,Complex.ofReal_re] at sum
    have re := (Finset.sum_eq_sum_iff_of_le
      (fun j _ => (Complex.re_le_norm _).trans (h j))).mp sum i (Finset.mem_univ _)
    have im := Complex.abs_re_eq_norm.mp (le_antisymm (Complex.abs_re_le_norm (σ (d i)))
      ((h i).trans (re.symm.le.trans (le_abs_self _))))
    exact Complex.ext re im

/-- The root test already works for a pivotal fusion category, with no
braiding, sphericity or restriction on the rank. -/
theorem exists_perron_conjugate_iff :
    (∃ σ : ℂ ≃+* ℂ, ∀ i, σ (d i) = f i) ↔
      aeval (∑ i, f i) (minpoly ℤ (∑ i, d i)) = 0 := by
  simp_rw [map_pivotalDimension_iff_sum]
  constructor
  · rintro ⟨σ,h⟩
    rw [← h]
    let e := σ.toRatAlgEquiv.toAlgHom.restrictScalars ℤ
    change aeval (e _) _ = 0
    rw [aeval_algHom_apply,minpoly.aeval,map_zero]
  · intro h
    have integral : IsIntegral ℤ (∑ i, d i) :=
      IsIntegral.sum _ fun i _ => pivotalDimension_isIntegral ℂ p i.rep
    obtain ⟨σ,e⟩ := exists_complex_lift_of_minpoly_root integral h
    exact ⟨σ.toRingEquiv,e⟩

end Pivotal

namespace RibbonStructure
variable [BraidedFusionCategory ℂ C] (r : RibbonStructure C)

/-- Positivity of the specified ribbon after a single scalar conjugation. -/
def HasPositiveConjugate : Prop :=
  ∃ σ : ℂ ≃+* ℂ,
    letI := FusionCategory.conjugate (C := C) σ
    letI := BraidedFusionCategory.ofExisting ℂ C
    PositiveRibbon r

theorem hasPositiveConjugate_iff :
    r.HasPositiveConjugate ↔ ∃ σ : ℂ ≃+* ℂ, ∀ i,
      σ (ribbonSimpleDimension r i) = (fusionFPDim ℂ i.rep : ℂ) := by
  apply exists_congr
  intro σ
  have w := conjugate_ribbonSimpleDimension r σ
  let := FusionCategory.conjugate (C := C) σ
  let := BraidedFusionCategory.ofExisting ℂ C
  exact forall_congr' fun i => eq_iff_eq_cancel_right.mpr (w i)

/-- A polynomial test for a Galois conjugate of the actual ribbon with
all dimensions positive. -/
theorem positive_conjugate_iff_root [Fintype (SimpleClass C)] :
    r.HasPositiveConjugate ↔
      aeval (∑ i : SimpleClass C, (fusionFPDim ℂ i.rep : ℂ))
        (minpoly ℤ (∑ i, ribbonSimpleDimension r i)) = 0 :=
  r.hasPositiveConjugate_iff.trans (exists_perron_conjugate_iff r.toBraidingTwist.toPivotal)

end RibbonStructure
end CatLib
