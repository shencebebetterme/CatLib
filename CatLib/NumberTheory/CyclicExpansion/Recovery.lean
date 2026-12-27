/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.NumberTheory.CyclicExpansion.Extraction

/-! # Recovery and uniqueness for cyclic expansions
-/

@[expose] public section
noncomputable section
namespace CatLib.CyclicExpansion
open scoped LaurentPolynomial
open Finset Filter Topology

/-- Normalized character average at level `2(r+1)`. -/
def average (t : ℕ → ℂˣ → ℂ) (m : ℤ) (r : ℕ) : ℂ :=
  let p := 2*(r+1)
  let N := 2*p
  let a := Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N)) (Complex.exp_ne_zero _)
  (∑ s : (ZMod N)ˣ, t p (a ^ (s : ZMod N).val) *
    (((a ^ (-m)) ^ (s : ZMod N).val : ℂˣ) : ℂ)) / N.totient

/-- The limit of the averages recovers each Laurent coefficient. -/
theorem tendsto_average {t : ℕ → ℂˣ → ℂ} {P : ℤ[T;T⁻¹]} (h : IsCyclicExpansion t P)
    (m : ℤ) : Tendsto (average t m) atTop (𝓝 (P.coeff m : ℂ)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨p₀,h₀⟩ := exists_conjugateSum_approx h m (half_pos hε)
  filter_upwards [eventually_ge_atTop p₀] with r hr
  let p := 2 * (r+1)
  let N := 2 * p
  have hp : p₀ ≤ p := by unfold p; omega
  have hn : 0 < N := by unfold N p; omega
  let : NeZero N := ⟨hn.ne'⟩
  let a := Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N)) (Complex.exp_ne_zero _)
  have ha : IsPrimitiveRoot a (2*p) :=
    IsPrimitiveRoot.coe_units_iff.mp (Complex.isPrimitiveRoot_exp N hn.ne')
  have ht := Nat.totient_pos.mpr hn
  have hc : (N.totient : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hr' : (0 : ℝ) < N.totient := by exact_mod_cast ht
  have hb := h₀ p hp (even_two_mul _) a ha N (dvd_refl _)
  rw [dist_eq_norm]
  unfold average
  dsimp only
  rw [div_sub' hc,mul_comm (N.totient : ℂ),norm_div,Complex.norm_natCast,div_lt_iff₀ hr']
  exact hb.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) hr')

/-- Uniqueness follows directly from recovery. -/
theorem unique {t : ℕ → ℂˣ → ℂ} {P Q : ℤ[T;T⁻¹]}
    (h : IsCyclicExpansion t P) (h' : IsCyclicExpansion t Q) : P = Q := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun m => ?_)
  exact Int.cast_injective (α := ℂ)
    (tendsto_nhds_unique (tendsto_average h m) (tendsto_average h' m))

/-- The polynomial of a cyclic expansion of a sequence that is eventually the value of a Laurent
polynomial is that polynomial. -/
theorem eq_of_eventually {t : ℕ → ℂˣ → ℂ} {P Q : ℤ[T;T⁻¹]} (h : IsCyclicExpansion t P) (p₀ : ℕ)
    (hQ : ∀ p ≥ p₀, Even p → ∀ a : ℂˣ, IsPrimitiveRoot a (2 * p) → t p a = LaurentPolynomial.eval₂ (Int.castRingHom ℂ) a Q) :
    P = Q := by
  refine unique h ⟨0, Fin.elim0, fun α => α.elim0, 0, p₀, fun p hp he =>
    ⟨0, fun n => by simp, fun a ha => ?_⟩⟩
  simp [hQ p hp he a ha, cyclicTerm]

end CatLib.CyclicExpansion
