/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:18:00 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SL2.Verma
public import CatLib.HopfAlgebra.Representation.TensorPower
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import Mathlib.RingTheory.Bialgebra.GroupLike
public import Mathlib.Order.Interval.Finset.Fin

/-! # Weight and raising operators in tensor powers of Verma modules

Words are indexed from the right, so the factors of K in the coproduct of E occur
at the positions strictly smaller than the position being raised. -/

@[expose] public section
noncomputable section
open scoped TensorProduct

namespace CatLib.QuantumSL2.Verma
open QuantumSL2Generator Hopf

variable {k : Type*} [Field k] (q s : kˣ) {n : ℕ}
local notation "Q" => (q : k)
local notation "S" => (s : k)

abbrev Tensor (k : Type*) [Field k] (n : ℕ) := ⨂[k]^n (ℕ →₀ k)

/-- The tensor with j-th letter F^(m j) v, indexed from the right. -/
def word (k : Type*) [Field k] (m : Fin n → ℕ) : Tensor k n :=
  PiTensorProduct.tprod k fun j => v k (m j.rev)

/-- Distinct words in the F-power basis are independent. -/
theorem word_independent (k : Type*) [Field k] (n : ℕ) :
    LinearIndependent k (word k (n := n)) := by
  let b := Basis.piTensorProduct
    (fun _ : Fin n => Finsupp.basisSingleOne : Fin n → Module.Basis ℕ k (ℕ →₀ k))
  have h : word k = fun m : Fin n → ℕ => b (m ∘ Fin.rev) := by
    funext m
    simp [b, word, v, Function.comp_def]
  rw [h]
  exact b.linearIndependent.comp (fun m => m ∘ Fin.rev)
    (fun _ _ h => funext fun j => by simpa using congrFun h j.rev)

theorem K_word (m : Fin n → ℕ) :
    tensorPowerRep (rep q s) n (gen q K) (word k m) =
      (S ^ n * Q⁻¹ ^ (2 * ∑ i, m i)) • word k m := by
  rw [tensorPowerRep_eq_map _ (isGroupLike_K q), word, PiTensorProduct.map_tprod]
  simp only [rep_gen, generator_K]
  rw [MultilinearMap.map_smul_univ, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Finset.mul_sum, Finset.prod_pow_eq_pow_sum]
  congr 3
  exact Equiv.sum_comp Fin.revPerm (fun j => 2 * m j)

private theorem E_word_site (m : Fin n → ℕ) (i : Fin n) :
    PiTensorProduct.tprod k (fun j =>
      if j < i.rev then rep q s 1 (v k (m j.rev))
      else if j = i.rev then rep q s (gen q E) (v k (m j.rev))
      else rep q s (gen q K) (v k (m j.rev))) =
      (raiseCoeff q s (m i) * (S ^ i.val * Q⁻¹ ^ (2 * ∑ j ∈ Finset.Iio i, m j))) •
        word k (m - Pi.single i 1) := by
  let c := fun j : Fin n =>
    (if j = i then raiseCoeff q s (m i) else 1) *
      (if j < i then S * Q⁻¹ ^ (2 * m j) else 1)
  have hc : (∏ j : Fin n, c j.rev) =
      raiseCoeff q s (m i) * (S ^ i.val * Q⁻¹ ^ (2 * ∑ j ∈ Finset.Iio i, m j)) := by
    rw [show (∏ j : Fin n, c j.rev) = ∏ j, c j from Equiv.prod_comp Fin.revPerm c]
    unfold c
    rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq', ← Finset.prod_filter]
    have hU : Finset.univ.filter (fun j => j < i) = Finset.Iio i := by ext; simp
    rw [hU, Finset.prod_mul_distrib, Finset.prod_const, Fin.card_Iio,
      Finset.mul_sum, Finset.prod_pow_eq_pow_sum]
  rw [← hc, word, ← MultilinearMap.map_smul_univ]
  apply congrArg
  funext j
  rcases lt_trichotomy j i.rev with h | rfl | h
  · have hij : i < j.rev := by simpa using (Fin.rev_lt_iff.mp (show j.rev.rev < i.rev by simpa using h))
    simp [c, h, hij.not_gt, hij.ne']
  · simp [c]
  · have hji : j.rev < i := Fin.rev_lt_iff.mp h
    simp [c, h.ne', h.not_gt, hji, hji.ne]

/-- E acts by raising each letter, multiplied by the total weight to its right. -/
theorem E_word (m : Fin n → ℕ) :
    tensorPowerRep (rep q s) n (gen q E) (word k m) =
      ∑ i : Fin n, (raiseCoeff q s (m i) * (S ^ i.val *
        Q⁻¹ ^ (2 * ∑ j ∈ Finset.Iio i, m j))) • word k (m - Pi.single i 1) := by
  unfold word
  rw [tensorPowerRep_skew_tprod _ (isSkewPrimitive_E q) IsGroupLikeElem.one,
    ← Equiv.sum_comp (Fin.revPerm (n := n))]
  exact Finset.sum_congr rfl fun i _ => E_word_site q s m i

end CatLib.QuantumSL2.Verma
end
