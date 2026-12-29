/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:41:29 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.WeightBasis
public import CatLib.HopfAlgebra.Quantum.DividedPowerHopf
public import CatLib.HopfAlgebra.FiniteModuleRep.InverseDual

/-! # Duality of integral weight bases

The dual of a weight basis has the opposite integral degrees. This uses
the antipode formulas on every divided power, so it remains valid when
distinct weights have the same torus eigenvalues. The evaluation and
coevaluation maps for both dualities preserve this grading.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open Module CategoryTheory MonoidalCategory TensorProduct HopfAlgebra LaurentPolynomial
open scoped TensorProduct Classical
set_option backward.isDefEq.respectTransparency false
variable {k ι α β : Type*} [Field k] {D : Datum k ι}
local notation "S" => Specialized D

variable {X : FiniteModuleRep k (Specialized D)} [CharZero k]
section Antipode
variable (D)

theorem antipode_torus (i : ι) :
    antipode k (specialize D (torus D i)) = specialize D (torusInv D i) := by
  refine (specializedAntipode_apply D _).trans (congrArg (specialize D) (Subtype.ext ?_))
  exact antipode_gen (generic D) (.K i)

theorem antipode_torusInv (i : ι) :
    antipode k (specialize D (torusInv D i)) = specialize D (torus D i) := by
  refine (specializedAntipode_apply D _).trans (congrArg (specialize D) (Subtype.ext ?_))
  exact antipode_gen (generic D) (.Kinv i)

theorem antipode_dp_pos (i : ι) (n : ℕ) :
    antipode k (dp D .pos i n) =
      ((-1 : k)^n * weight (D.param i) (-(n : ℤ)*(n-1))) •
        (dp D .pos i n * specialize D (torusInv D i) ^ n) := by
  have e : integralAntipode D (power D .pos i n) =
      ((-1 : Coeff)^n * T (D.d i * (-(n : ℤ)*(n-1)))) •
        (power D .pos i n * torusInv D i ^ n) :=
    Subtype.ext (generic_antipode_pos D i n)
  refine (specializedAntipode_apply D _).trans ?_
  rw [e, specialize_smul, map_mul, map_pow, map_neg, map_one,
    map_local_weight _ _ (eval_weight _), map_mul, map_pow]
  rfl

theorem antipode_dp_neg (i : ι) (n : ℕ) :
    antipode k (dp D .neg i n) =
      ((-1 : k)^n * weight (D.param i) (-(-(n : ℤ)*(n-1)))) •
        (specialize D (torus D i) ^ n * dp D .neg i n) := by
  have e : integralAntipode D (power D .neg i n) =
      ((-1 : Coeff)^n * T (D.d i * -(-(n : ℤ)*(n-1)))) •
        (torus D i ^ n * power D .neg i n) :=
    Subtype.ext (generic_antipode_neg D i n)
  refine (specializedAntipode_apply D _).trans ?_
  rw [e, specialize_smul, map_mul, map_pow, map_neg, map_one,
    map_local_weight _ _ (eval_weight _), map_mul, map_pow]
  rfl

private theorem antipode_power (x : Specialized D) (n : ℕ) :
    antipode k (x ^ n) = antipode k x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, antipode_mul_antidistrib, ih, pow_succ']

omit [CharZero k] in
private theorem torusInv_cancel (i : ι) (n : ℕ) :
    specialize D (torusInv D i) ^ n * specialize D (torus D i) ^ n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ, ← mul_assoc, mul_assoc (specialize D (torusInv D i)) (_ ^ n), ih, mul_one]
    exact (generator_relations D).inv_left i

theorem inverseAntipode_torus (i : ι) :
    (hasBijectiveAntipode D).inverse (specialize D (torus D i)) = specialize D (torusInv D i) := by
  rw [← antipode_torusInv D i, HasBijectiveAntipode.inverse_antipode]

theorem inverseAntipode_dp_pos (i : ι) (n : ℕ) :
    (hasBijectiveAntipode D).inverse (dp D .pos i n) =
      ((-1 : k)^n * weight (D.param i) (-(n : ℤ)*(n-1)))⁻¹ •
        (specialize D (torusInv D i) ^ n * dp D .pos i n) := by
  apply (hasBijectiveAntipode D).1
  rw [HasBijectiveAntipode.antipode_inverse, map_smul, antipode_mul_antidistrib,
    antipode_power, antipode_torusInv, antipode_dp_pos, smul_mul_assoc, mul_assoc,
    torusInv_cancel, mul_one]
  symm
  apply inv_smul_smul₀
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (Units.ne_zero _)

theorem inverseAntipode_dp_neg (i : ι) (n : ℕ) :
    (hasBijectiveAntipode D).inverse (dp D .neg i n) =
      ((-1 : k)^n * weight (D.param i) (-(-(n : ℤ)*(n-1))))⁻¹ •
        (dp D .neg i n * specialize D (torus D i) ^ n) := by
  apply (hasBijectiveAntipode D).1
  rw [HasBijectiveAntipode.antipode_inverse, map_smul, antipode_mul_antidistrib,
    antipode_power, antipode_torus, antipode_dp_neg, mul_smul_comm, ← mul_assoc,
    torusInv_cancel, one_mul]
  symm
  apply inv_smul_smul₀
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (Units.ne_zero _)

end Antipode

omit [CharZero k] in
theorem HasWeight.torusInv_apply {a : ι → ℤ} {v : X.V} (h : HasWeight D X a v) (i : ι) :
    X.ρ (specialize D (torusInv D i)) v = weight (D.param i) (-a i) • v := by
  have e : specialize D (torusInv D i) * specialize D (torus D i) = 1 :=
    (generator_relations D).inv_left i
  calc
    _ = X.ρ (specialize D (torusInv D i))
        (weight (D.param i) (-a i) • weight (D.param i) (a i) • v) := by
      rw [smul_smul, ← weight_add, neg_add_cancel, weight_zero, one_smul]
    _ = _ := by
      rw [← h i, map_smul, ← Module.End.mul_apply, ← map_mul, e, map_one, Module.End.one_apply]

omit [CharZero k] in
theorem eigen_pow (x : S) {v : X.V} {u : k} (h : X.ρ x v = u • v) (n : ℕ) :
    X.ρ (x ^ n) v = u ^ n • v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, map_mul, Module.End.mul_apply, h, map_smul, ih, smul_smul, pow_succ']

namespace WeightBasis
variable (p : WeightBasis D X α)

/-- A contragredient whose twisting map inverts the torus and preserves
the support of the divided powers inherits the negated grading. -/
def contragredient (A : S →ₗ[k] S) (s1 : A 1 = 1)
    (sm : ∀ x y, A (x * y) = A y * A x)
    (ht : ∀ i, A (specialize D (torus D i)) = specialize D (torusInv D i))
    (hdp : ∀ s i n b, ∃ z : k, X.ρ (A (dp D s i n)) (p.basis b) =
      z • X.ρ (dp D s i n) (p.basis b)) :
    WeightBasis D (FiniteModuleRep.dualOf X A s1 sm) α := by
  let := p.basis.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 k X.V)
  refine ⟨p.basis.dualBasis, fun a => -p.degree a, ?_, ?_⟩
  · intro a i
    change (X.ρ (A (specialize D (torus D i)))).dualMap (p.basis.dualBasis a) =
      weight (D.param i) (-p.degree a i) • p.basis.dualBasis a
    apply p.basis.ext
    intro b
    rw [LinearMap.dualMap_apply, ht, (p.toral b).torusInv_apply, map_smul,
      LinearMap.smul_apply, Basis.dualBasis_apply_self]
    split
    · next h => rw [h]
    · simp
  · intro s i n a b h
    obtain ⟨z,hz⟩ := hdp s i n b
    change p.basis.dualBasis.repr
      ((X.ρ (A (dp D s i n))).dualMap (p.basis.dualBasis a)) b ≠ 0 at h
    rw [Basis.dualBasis_repr, LinearMap.dualMap_apply, hz, map_smul,
      Basis.dualBasis_apply, smul_eq_mul] at h
    rw [p.shift s i n b a (right_ne_zero_of_mul h)]
    abel

/-- The antipode dual has the ordinary dual basis and negated integral degrees. -/
def dual (p : WeightBasis D X α) : WeightBasis D (FiniteModuleRep.dual X) α := by
  refine p.contragredient (antipode k) antipode_one antipode_mul_antidistrib
    (antipode_torus D) ?_
  intro s i n b
  cases s with
  | pos =>
    rw [antipode_dp_pos, map_smul, LinearMap.smul_apply, map_mul, Module.End.mul_apply,
      eigen_pow _ ((p.toral b).torusInv_apply i), map_smul, smul_smul]
    exact ⟨_,rfl⟩
  | neg =>
    rw [antipode_dp_neg, map_smul, LinearMap.smul_apply, map_mul, Module.End.mul_apply,
      eigen_pow _ (hasWeight_dp D (p.toral b) .neg i n i), smul_smul]
    exact ⟨_,rfl⟩

/-- The inverse-antipode dual has the same integral grading. -/
def inverseDual (p : WeightBasis D X α) :
    WeightBasis D (FiniteModuleRep.inverseDual (hasBijectiveAntipode D) X) α := by
  let h := hasBijectiveAntipode D
  refine p.contragredient h.inverse.toLinearMap h.inverse_one h.inverse_mul
    (inverseAntipode_torus D) ?_
  intro s i n b
  change ∃ z : k, X.ρ ((hasBijectiveAntipode D).inverse (dp D s i n)) (p.basis b) = _
  cases s with
  | pos =>
    rw [inverseAntipode_dp_pos, map_smul, LinearMap.smul_apply, map_mul, Module.End.mul_apply,
      eigen_pow _ ((hasWeight_dp D (p.toral b) .pos i n).torusInv_apply i), smul_smul]
    exact ⟨_,rfl⟩
  | neg =>
    rw [inverseAntipode_dp_neg, map_smul, LinearMap.smul_apply, map_mul, Module.End.mul_apply,
      eigen_pow _ (p.toral b i), map_smul, smul_smul]
    exact ⟨_,rfl⟩

@[simp] theorem dual_degree (a : α) : p.dual.degree a = -p.degree a := rfl
@[simp] theorem inverseDual_degree (a : α) : p.inverseDual.degree a = -p.degree a := rfl

omit [CharZero k] in
/-- Coevaluation in the chosen homogeneous basis. The tensor on the
left uses Mathlib's arbitrary vector-space basis. -/
theorem coevaluation_eq [Fintype α] :
    coevaluation k X.V 1 = ∑ a, p.basis a ⊗ₜ[k] p.basis.dualBasis a := by
  apply (TensorProduct.comm k X.V (Module.Dual k X.V)).injective
  apply (dualTensorHomEquiv k X.V X.V).injective
  apply LinearMap.ext
  intro x
  rw [coevaluation_apply_one]
  simp only [map_sum, TensorProduct.comm_tmul, LinearMap.sum_apply, dualTensorHomEquiv_tmul,
    Basis.dualBasis_apply, Basis.coord_apply, Basis.sum_repr]

/-- Evaluation contracts only equal basis indices, hence has degree zero. -/
theorem dualEvaluation_preserves :
    (p.dual.tensor p).Preserves (unit D) (FiniteModuleRep.dualEvaluation X) := by
  let := p.basis.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 k X.V)
  rintro ⟨a,b⟩ ⟨⟩ h
  erw [Basis.tensorProduct_apply p.basis.dualBasis p.basis a b,
    FiniteModuleRep.dualEvaluation_apply, Basis.dualBasis_apply_self] at h
  have e : b = a := by
    by_contra ne
    erw [Basis.singleton_repr PUnit k, ite_eq_right ne] at h
    exact h rfl
  change 0 = -p.degree a + p.degree b
  rw [e, neg_add_cancel]

/-- The coevaluation tensor is supported on opposite weights. -/
theorem dualCoevaluation_preserves :
    (unit D).Preserves (p.tensor p.dual) (FiniteModuleRep.dualCoevaluation X) := by
  let := p.basis.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 k X.V)
  rintro ⟨⟩ ⟨a,b⟩ h
  erw [Basis.singleton_apply PUnit k] at h
  change (p.basis.tensorProduct p.basis.dualBasis).repr (coevaluation k X.V 1) (a,b) ≠ 0 at h
  rw [p.coevaluation_eq, map_sum, Finsupp.finsetSum_apply] at h
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [← Basis.tensorProduct_apply, Basis.repr_self, Finsupp.single_apply] at hi
  have e : (i,i) = (a,b) := by by_contra ne; exact hi (ite_eq_right ne)
  change p.degree a + -p.degree b = 0
  rw [← (Prod.mk.inj e).1, ← (Prod.mk.inj e).2, add_neg_cancel]

/-- Evaluation with the inverse-antipode action is graded in the reverse order. -/
theorem inverseEvaluation_preserves :
    letI := FiniteModuleRep.inverseExactPairing (hasBijectiveAntipode D) X
    (p.tensor p.inverseDual).Preserves (unit D)
      (ε_ (FiniteModuleRep.inverseDual (hasBijectiveAntipode D) X) X) := by
  let := p.basis.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 k X.V)
  rintro ⟨a,b⟩ ⟨⟩ h
  erw [Basis.tensorProduct_apply p.basis p.basis.dualBasis a b,
    FiniteModuleRep.inverseEvaluation_apply, Basis.dualBasis_apply_self] at h
  have e : a = b := by
    by_contra ne
    erw [Basis.singleton_repr PUnit k, ite_eq_right ne] at h
    exact h rfl
  change 0 = p.degree a + -p.degree b
  rw [e, add_neg_cancel]

/-- Coevaluation with the inverse-antipode action has reversed tensor factors. -/
theorem inverseCoevaluation_preserves :
    letI := FiniteModuleRep.inverseExactPairing (hasBijectiveAntipode D) X
    (unit D).Preserves (p.inverseDual.tensor p)
      (η_ (FiniteModuleRep.inverseDual (hasBijectiveAntipode D) X) X) := by
  let := p.basis.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 k X.V)
  rintro ⟨⟩ ⟨a,b⟩ h
  erw [FiniteModuleRep.inverseCoevaluation_apply, Basis.singleton_apply PUnit k] at h
  change (p.basis.dualBasis.tensorProduct p.basis).repr
    (TensorProduct.comm k X.V (Module.Dual k X.V) (coevaluation k X.V 1)) (a,b) ≠ 0 at h
  rw [p.coevaluation_eq, map_sum, map_sum, Finsupp.finsetSum_apply] at h
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [TensorProduct.comm_tmul, ← Basis.tensorProduct_apply, Basis.repr_self,
    Finsupp.single_apply] at hi
  have e : (i,i) = (a,b) := by by_contra ne; exact hi (ite_eq_right ne)
  change -p.degree a + p.degree b = 0
  rw [← (Prod.mk.inj e).1, ← (Prod.mk.inj e).2, neg_add_cancel]

end WeightBasis
end CatLib.QuantumGroup.Lusztig
