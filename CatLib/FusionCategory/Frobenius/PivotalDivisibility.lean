/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:58:00 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.FieldDivisibility
public import CatLib.FusionCategory.Finiteness.Braidings
public import CatLib.FusionCategory.Dimension.PivotalSlope
public import CatLib.FusionCategory.Center.PivotalDimensionSquare

/-! # The pivotal quotient over an algebraically closed field

The two pivotal dimensions have torsion ratio by the slope
automorphism. Thus the square of the pivotal quotient is an integral
multiple of the intrinsic square, even for nonspherical pivots.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Fields
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000


variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]

theorem slope_torsion (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] (p : PivotalStructure C) (X : C) [Simple X] :
    ∃ n : ℕ, 0 < n ∧ (pivotalDimension k p (Xᘁ : C) / pivotalDimension k p X) ^ n = 1 := by
  let s := pivotalSlopeAut k p
  let := finite_tensorIdentityAut k C
  obtain ⟨z, hz⟩ := endomorphism_simple_eq_smul_id k (s.app X)
  have eq : pivotalDimension k p (Xᘁ : C) / pivotalDimension k p X = z := by
    apply (div_eq_iff (show pivotalDimension k p X ≠ 0 from
      simple_quantumDimension_ne_zero k (X := X) (p.iso.app X))).mpr
    rw [← pivotalSlopeAut_trace, show (pivotalSlopeAut k p).app X = z • 𝟙 X from hz.symm,
      Linear.smul_comp, Category.id_comp]
    exact (quantumDimensionLinear k X).map_smul z (p.iso.hom.app X)
  have pow (n : ℕ) : (s ^ n).app X = z ^ n • 𝟙 X := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, TensorIdentityAut.mul_app, ih, ← hz, Linear.smul_comp, Linear.comp_smul,
        Category.id_comp, smul_smul, pow_succ]
  rw [eq]
  refine ⟨orderOf s, orderOf_pos s, smul_left_injective k (id_nonzero X) ?_⟩
  dsimp only
  rw [← pow, pow_orderOf_eq_one, TensorIdentityAut.one_app, one_smul]

theorem NormDivisibility.pivotal (h : NormDivisibility k C) (p : PivotalStructure C)
    (X : C) [Simple X] :
    IsIntegral ℤ (TensorCategory.globalDim k C / pivotalDimension k p X) := by
  obtain ⟨n, hn, he⟩ := slope_torsion k p X
  have t : IsIntegral ℤ (pivotalDimension k p (Xᘁ : C) / pivotalDimension k p X) := by
    apply IsIntegral.of_pow hn
    rw [he]
    exact isIntegral_one
  have i := h.simple X
  rw [squaredNorm_eq_of_scalar k (X := X) (p.iso.app X), squaredNorm_pivotal] at i
  let : Simple (Xᘁ : C) := simple_rightDual k X
  have ne : pivotalDimension k p (Xᘁ : C) ≠ 0 :=
    simple_quantumDimension_ne_zero k (X := (Xᘁ : C)) (p.iso.app (Xᘁ : C))
  apply IsIntegral.of_pow (by decide : 0 < 2)
  convert i.mul t using 1
  rw [div_pow, ← div_div, div_mul_div_cancel₀ ne, div_div, sq (pivotalDimension k p X)]

end CatLib.Frobenius.Fields
