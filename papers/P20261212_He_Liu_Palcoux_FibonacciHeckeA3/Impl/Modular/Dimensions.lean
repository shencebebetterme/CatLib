/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Modular.Recognition
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Transport

/-! # Center recognition from dimensions and twists

Only the list of pairs of positive dimensions and twists is needed in
the two base ranks. The unit is distinguished by its dimension and
the norm of the first column determines the global scaling. The induced
unit fixes its positive sign.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification
open CategoryTheory MonoidalCategory FusionCenter Matrix
open scoped goldenRatio Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
attribute [local instance] centerRigid fusionCategory_center

namespace HeckeSpectrum
open HeckeCenter FusionCenter.Restriction

theorem square_sum : ∑ i, scaledS i 0 ^ 2 = 3600 := by
  let a i := (scaledSKey i 0).1
  let b i := (scaledSKey i 0).2
  have p : ∑ i, (a i ^ 2 + b i ^ 2) = 3600 := by decide +kernel
  have q : ∑ i, (2 * a i * b i + b i ^ 2) = 0 := by decide +kernel
  calc
    _ = ((∑ i, (a i ^ 2 + b i ^ 2) : ℤ) : ℝ) +
        ((∑ i, (2 * a i * b i + b i ^ 2) : ℤ) : ℝ) * φ := by
      simp only [Int.cast_sum,Finset.sum_mul,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      change ((a i : ℝ) + b i * φ) ^ 2 = _
      push_cast
      linear_combination (b i : ℝ)^2 * Real.goldenRatio_sq
    _ = _ := by rw [p,q]; norm_num

variable {D : Type*} [Category* D] [FusionCategory ℂ D]
  (p : PivotalStructure D) (hs : p.IsSpherical) (e : Fin 29 ≃ SimpleClass (Center D))
local notation "R" => ribbonCenterOfSpherical ℂ p hs
local notation "S" => sphericalS p hs
variable (dims : ∀ i, ribbonSimpleDimension (ribbonCenterOfSpherical ℂ p hs) (e i) = ((scaledS i 0 / scaledS 0 0 : ℝ) : ℂ))

include dims in
theorem unit_of_dimensions : e 0 = fusionUnitClass ℂ := by
  let := FusionCategory.center ℂ D
  obtain ⟨j,hj⟩ := e.surjective (fusionUnitClass ℂ)
  have u : ribbonSimpleDimension R (e j) = 1 := by
    rw [hj]
    exact ribbonDimension_vacuum_over (C := Center D) ℂ R
  rw [dims] at u
  have eq : scaledS j 0 = scaledS 0 0 := (div_eq_one_iff_eq
    (first_positive 0).ne').mp (by exact_mod_cast u)
  have key := GoldenRatio.coeff eq
  have h := (show ∀ i, scaledSKey i 0 = scaledSKey 0 0 → i = 0 by decide +kernel)
    j (Prod.ext key.1 key.2)
  exact h ▸ hj

include dims in
theorem vacuum_of_dimensions (i : Fin 29) :
    60 * S (e i) (e 0) = Modular.col 0 i := by
  let := SimpleClass.fintype ℂ D
  let := Fintype.ofEquiv (Fin 29) e
  let g := ∑ j : SimpleClass D, pivotalDimension ℂ p j.rep ^ 2
  let z := (scaledS 0 0 : ℂ) * g
  have zero := unit_of_dimensions p hs e dims
  have eq (j) : z * S (e j) (e 0) = (scaledS j 0 : ℂ) := by
    rw [zero]
    change z * ((R).sMatrix ℂ (e j) (fusionUnitClass ℂ) / g) = _
    rw [sMatrix_swap,ModularDimension.sMatrix_vacuum,ribbonTrace_id_eq_ribbonSimpleDimension,
      dims,Complex.ofReal_div]
    have nz : g ≠ 0 := sphericalGlobalDimension_ne_zero p hs
    have pos : (scaledS 0 0 : ℂ) ≠ 0 := by exact_mod_cast (first_positive 0).ne'
    unfold z
    field_simp
  let m := ∑ j, scaledS j 0 * (FusionCenter.Restriction.vacuum (e j) : ℝ)
  have mass : (m : ℂ) = z := by
    have fix := s_fixed p hs R (centerBraidingTwist_induced p) (e 0)
    rw [← e.sum_comp,show FusionCenter.Restriction.vacuum (e 0) = 1 by rw [zero,vacuum_unit],Nat.cast_one] at fix
    have symm (j) : S (e j) (e 0) = S (e 0) (e j) := congrArg (· / g) (sMatrix_swap R _ _)
    dsimp only [m]
    simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,← eq,symm,
      mul_assoc,← Finset.mul_sum]
    exact (congrArg (z * ·) fix).trans (mul_one z)
  have ortho := congrArg (fun A : Matrix (SimpleClass (Center D)) _ ℂ => A (e 0) (e 0))
    (centerNormalizedS_unitary p hs R (centerBraidingTwist_induced p))
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply_eq,Complex.star_def] at ortho
  rw [← e.sum_comp] at ortho
  have norm : 3600 = m^2 := by
    apply Complex.ofReal_injective
    rw [← square_sum,Complex.ofReal_sum,Complex.ofReal_pow]
    calc
      _ = conj z * z * (∑ j, conj (S (e j) (e 0)) * S (e j) (e 0)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        have v := congrArg conj (eq j)
        rw [map_mul,Complex.conj_ofReal] at v
        rw [Complex.ofReal_pow,sq,mul_mul_mul_comm,v,eq]
      _ = _ := by
        change _ * (∑ j, conj (centerNormalizedS p R (e j) (e 0)) * centerNormalizedS p R (e j) (e 0)) = _
        rw [ortho,mul_one,← mass,Complex.conj_ofReal,sq]
  have pos : 0 ≤ m := Finset.sum_nonneg fun j _ =>
    mul_nonneg (first_positive j).le (Nat.cast_nonneg _)
  have root : m = 60 := by nlinarith
  rw [← mass] at eq
  simpa only [root,Complex.ofReal_ofNat,Modular.col] using eq i

include dims in
/-- Construct a numbered center from the simultaneous list of dimensions
and twist eigenvalues. -/
def of_dimensions (z : ℂ) (prim : IsPrimitiveRoot z 60) (emb : (φ : ℂ) = 1 + z^12 + z^48)
    (twists : ∀ i, twistScalar ℂ R (e i) = z ^ twistExponent i) : HeckeSpectrum D where
  p := p
  spherical := hs
  e := e
  unit := unit_of_dimensions p hs e dims
  z := z
  prim := prim
  emb := emb
  vacuum := vacuum_of_dimensions p hs e dims
  twists := twists

/-- For a positive center, FP dimensions of the underlying objects and
twists alone give the seven columns used in the Morita classification. -/
def center_of_pairs (rank : Nat.card (SimpleClass D) = 24 ∨ Nat.card (SimpleClass D) = 7)
    (positive : Positive p hs)
    (fp : ∀ i, fusionFPDim ℂ (e i).rep.1 = scaledS i 0 / scaledS 0 0)
    (z : ℂ) (prim : IsPrimitiveRoot z 60) (emb : (φ : ℂ) = 1 + z^12 + z^48)
    (twists : ∀ i, twistScalar ℂ R (e i) = z ^ twistExponent i) : HeckeCenter D := by
  let := FusionCategory.center ℂ D
  let := BraidedFusionCategory.ofExisting ℂ (Center D)
  have pos : PositiveRibbon R := positive
  refine (of_dimensions p hs e ?_ z prim emb twists).toCenter rank
  intro i
  rw [pos,← fpDim_center_underlying,fp]

end HeckeSpectrum
end CatLib.MoritaClassification
