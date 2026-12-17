/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.TraceValues

/-! # The indicator row for the rank-six candidate

On the support of `candidate 0 3`, the row `(S T² S)₀` equals the
difference `S₄ - S₀`. Here we use exactly the twist powers and the
twist-one columns from the authors' modular datum in `FixedVectors`.
The reduction takes place in the same cyclotomic basis as Appendix A.
-/

@[expose] public section
namespace CatLib.MoritaClassification
namespace Restriction
open Traces
open scoped goldenRatio

private def phase₂ (j : Fin 29) : Fin 60 := ⟨(twistExponent j * 2) % 60, Nat.mod_lt _ (by decide)⟩

private def basis (a b : ℤ) (w : Fin 60) (i : Fin 16) : ℤ :=
  (a + b) * powers w i + b * (powers (w + 12) i + powers (w + 48) i)

private def product (j : Fin 29) (k : Fin 7) : Fin 16 → ℤ :=
  let x := scaledSKey j 0
  let y := scaledSKey j k
  basis (x.1*y.1 + x.2*y.2) (x.1*y.2 + x.2*y.1 + x.2*y.2) (phase₂ j)

private def entry (j : Fin 29) (k : Fin 7) : Fin 16 → ℤ :=
  basis (scaledSKey j k).1 (scaledSKey j k).2 0

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem check : ∀ k : Fin 7, candidate 0 3 (twistOne k) ≠ 0 → ∀ i,
    (∑ j, product j k i) = 60 * (entry 4 k i - entry 0 k i) := by
  intro k
  fin_cases k <;> decide +kernel

variable {z : ℂ} (prim : IsPrimitiveRoot z 60) (emb : (φ : ℂ) = 1 + z^12 + z^48)
include prim emb

private theorem basis_eval (a b : ℤ) (w : Fin 60) :
    eval z (basis a b w) = ((a : ℂ) + b * φ) * z ^ w.val := by
  have eq : eval z (basis a b w) =
      ((a : ℂ) + b) * eval z (powers w) +
      b * (eval z (powers (w + 12)) + eval z (powers (w + 48))) := by
    simp only [eval, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [basis]
    push_cast
    ring
  rw [eq, eval_add prim w 12, eval_add prim w 48, eval_pow prim, emb]
  norm_num
  ring

private theorem product_eval (j : Fin 29) (k : Fin 7) :
    eval z (product j k) = (z ^ twistExponent j)^2 * scaledS j 0 * scaledS j k := by
  unfold product
  dsimp only
  rw [basis_eval prim emb]
  have sq : (φ : ℂ)^2 = φ + 1 := by exact_mod_cast Real.goldenRatio_sq
  have pow : z ^ (phase₂ j).val = (z ^ twistExponent j)^2 := by
    rw [← pow_mul]
    exact (pow_eq_pow_mod _ prim.pow_eq_one).symm
  rw [pow]
  simp only [scaledS, Int.cast_add, Int.cast_mul, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_intCast]
  linear_combination -(scaledSKey j 0).2 * (scaledSKey j k).2 * (z ^ twistExponent j)^2 * sq

private theorem entry_eval (j : Fin 29) (k : Fin 7) : eval z (entry j k) = scaledS j k := by
  rw [entry, basis_eval prim emb]
  simp [scaledS]

/-- A squared-twist sum on each of the four columns occurring at `(0,3)`. -/
theorem indicator_row (k : Fin 7) (hk : candidate 0 3 (twistOne k) ≠ 0) :
    ∑ j, (z ^ twistExponent j)^2 * scaledS j 0 * scaledS j k =
      60 * ((scaledS 4 k : ℂ) - scaledS 0 k) := by
  simp_rw [← product_eval prim emb, ← entry_eval prim emb]
  unfold eval
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← Int.cast_sum, check k hk]
  simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_sub, sub_mul, mul_assoc,
    Finset.sum_sub_distrib, ← Finset.mul_sum]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
omit prim emb in
private theorem exceptional_check : ∀ k : Fin 7, candidate 2 1 (twistOne k) ≠ 0 → ∀ i,
    (∑ j, product j k i) = 60 * (entry 1 k i - entry 5 k i) := by
  intro k
  fin_cases k <;> decide +kernel

/-- For the exceptional row the same functional is the difference
between the rows at central labels one and five. -/
theorem exceptional_indicator_row (k : Fin 7) (hk : candidate 2 1 (twistOne k) ≠ 0) :
    ∑ j, (z ^ twistExponent j)^2 * scaledS j 0 * scaledS j k =
      60 * ((scaledS 1 k : ℂ) - scaledS 5 k) := by
  simp_rw [← product_eval prim emb, ← entry_eval prim emb]
  unfold eval
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← Int.cast_sum, exceptional_check k hk]
  simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_sub, sub_mul, mul_assoc,
    Finset.sum_sub_distrib, ← Finset.mul_sum]

end Restriction
end CatLib.MoritaClassification
