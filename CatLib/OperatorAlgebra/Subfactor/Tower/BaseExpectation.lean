/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:44:00 +08:00
-/
module

public import CatLib.OperatorAlgebra.Subfactor.Tower.StarBasis

/-! # The conditional expectation to the base of a Jones tower

Iterating the horizontal expectations gives a trace-preserving map from each
level to the base. Products of the one-step Pimsner–Popa bases are a frame
for this map, of weight equal to the corresponding power of the index.
-/

@[expose] public section
noncomputable section

namespace CatLib.Subfactor.Tower

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-- Compose the trace-preserving expectations all the way down to level zero. -/
def baseExp (T : ℕ → StarSubalgebra ℂ B) (tr : B →ₗ[ℂ] ℂ) : ℕ → B → B
  | 0, x => x
  | k + 1, x => baseExp T tr k (cexp T tr k x)

theorem baseExp_mem {k : ℕ} {x : B} (hx : x ∈ T k) :
    baseExp T tr k x ∈ T 0 := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih => exact ih (cexp_mem T tr k x)

theorem tr_baseExp_mul (h : IsAlgebraicJonesTower T e tr) {k : ℕ} {x z : B}
    (hx : x ∈ T k) (hz : z ∈ T 0) : tr (baseExp T tr k x * z) = tr (x * z) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [baseExp, ih (cexp_mem T tr k x), tr_cexp_mul h hx (h.mono_le (Nat.zero_le k) hz)]

theorem baseExp_star (h : IsAlgebraicJonesTower T e tr) {k : ℕ} {x : B} (hx : x ∈ T k) :
    baseExp T tr k (star x) = star (baseExp T tr k x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [baseExp, cexp_star h hx, ih (cexp_mem T tr k x), baseExp]

theorem baseExp_central (h : IsAlgebraicJonesTower T e tr)
    (hc : ∀ x ∈ relativeCommutant (T 0) (T 0), ∃ c : ℂ, x = c • (1 : B)) {k : ℕ} {x : B}
    (hx : x ∈ relativeCommutant (T 0) (T k)) : baseExp T tr k x = tr x • (1 : B) := by
  induction k generalizing x with
  | zero => exact h.eq_tr_smul_one_of_mem_relativeCommutant hc hx
  | succ k ih =>
    rw [baseExp, ih (cexp_mem_relativeCommutant h (Nat.zero_le k) hx),
      tr_cexp h (StarSubalgebra.mem_inf.mp hx).2]

/-- A finite frame for the entire inclusion, with its exact index element. -/
theorem exists_baseFrame (h : IsAlgebraicJonesTower T e tr)
    (hs : ∀ i, ∃ (n : ℕ) (a : Fin n → B), IsBasisPairAt T e i a fun j => star (a j)) (k : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (b : ι → B), (∀ i, b i ∈ T k) ∧
      (∀ x ∈ T k, ∑ i, b i * baseExp T tr k (star (b i) * x) = x) ∧
      ∑ i, b i * star (b i) = ((tr (e 1))⁻¹ ^ k) • (1 : B) := by
  induction k with
  | zero =>
    refine ⟨Unit, inferInstance, fun _ => 1, fun _ => one_mem _, ?_, ?_⟩
    · intro x _
      simp [baseExp]
    · simp
  | succ k ih =>
    obtain ⟨ι, fi, b, hb, hexp, hsum⟩ := ih
    obtain ⟨n, a, ha⟩ := hs k
    refine ⟨Fin n × ι, inferInstance, fun p => a p.1 * b p.2,
      fun p => mul_mem (ha.1 p.1) (h.mono k (hb p.2)), ?_, ?_⟩
    · intro x hx
      rw [Fintype.sum_prod_type]
      refine Eq.trans ?_ (ha.sum_mul_cexp h hx)
      refine Finset.sum_congr rfl fun i _ => ?_
      have hy := mul_mem (star_mem (ha.1 i)) hx
      calc
        _ = a i * ∑ j, b j * baseExp T tr k (star (b j) * cexp T tr k (star (a i) * x)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [star_mul, mul_assoc (star (b j)), baseExp,
            cexp_mul_left h (star_mem (hb j)) hy, mul_assoc]
        _ = _ := by rw [hexp _ (cexp_mem _ _ _ _)]
    · rw [Fintype.sum_prod_type]
      have aux : ∀ i, ∑ j, a i * b j * star (a i * b j) =
          ((tr (e 1))⁻¹ ^ k) • (a i * star (a i)) := by
        intro i
        simp only [star_mul, mul_assoc]
        rw [← Finset.mul_sum]
        simp_rw [← mul_assoc (b _) (star (b _))]
        rw [← Finset.sum_mul, hsum, smul_mul_assoc, one_mul, mul_smul_comm]
      have hidx : ∑ i, a i * star (a i) = (tr (e 1))⁻¹ • (1 : B) := by
        rw [← ha.smul_sum_mul h, inv_smul_smul₀ h.tau_ne_zero]
      rw [Finset.sum_congr rfl fun i _ => aux i, ← Finset.smul_sum, hidx, smul_smul, pow_succ]

end CatLib.Subfactor.Tower
