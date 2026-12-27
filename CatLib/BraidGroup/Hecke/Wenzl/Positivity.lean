/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.BraidGroup.Hecke.Wenzl.LimitTrace

@[expose] public section
/-! # Wenzl positivity

The path model identifies the unique Markov functional at Wenzl's
parameter with a weighted trace of unitary representations. In particular
its value on every square is real and nonnegative.
-/

namespace CatLib.HeckeAlgebra
namespace Wenzl
open scoped ComplexConjugate ComplexOrder Real
variable {k l : ℕ} [NeZero l]

/-- Wenzl's parameter is real and strictly positive. -/
theorem eta_pos (hk : 2 ≤ k) (hkl : k < l) : 0 < eta l k := by
  have hl : 3 ≤ l := by omega
  have hn : (3 : ℝ) ≤ l := by exact_mod_cast hl
  have hcos : 0 < Real.cos (π / l) := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · have : 0 < π / l := by positivity
      linarith [Real.pi_pos]
    · rw [div_lt_div_iff₀ (by linarith) two_pos]
      nlinarith [Real.pi_pos]
  have hsin {a : ℕ} (h : 0 < a) (h' : a < l) : 0 < Real.sin (π * a / l) := by
    simpa [SlTwo.Height.sn] using SlTwo.Height.sn_pos h h'
  rw [eta, eta_eq_sin hl (by omega) hkl, Complex.zero_lt_real]
  exact div_pos (hsin (by omega) (by omega)) (mul_pos (mul_pos two_pos hcos)
    (hsin (by omega) hkl))

/-- The trace is uniquely determined by the value on the first idempotent. -/
theorem limitTrace_iff (hl : 3 ≤ l) (hk : 1 ≤ k) (hkl : k < l)
    (tr : Limit ℂ (root l - 1) (root l) →ₗ[ℂ] ℂ) :
    IsMarkovTrace (root l) tr ∧ tr (toLimit _ _ 2 (idem (root l) 0)) = eta l k ↔
    tr = limitTrace hl hk hkl := by
  have ht := limitTrace_markov hl hk hkl
  exact ⟨fun h => IsMarkovTrace.unique (one_add_root_ne_zero hl) h.1 ht.1
    (h.2.trans ht.2.symm), fun e => e.symm ▸ ht⟩

end Wenzl
open scoped ComplexConjugate ComplexOrder Real

/-- Wenzl's positive Markov trace and the unique conjugate-linear
involution making the standard braid generators unitary. -/
theorem markovTrace_positive_of_root (k l : ℕ) (hk : 2 ≤ k) (hkl : k < l) (q : ℂ)
    (hq : q = Complex.exp (2 * π * Complex.I / l)) :
    1 + q ≠ 0 ∧ q ^ k ≠ 1 ∧
    let η := (q - q ^ k) / ((1 + q) * (1 - q ^ k))
    let A := Limit ℂ (q-1) q
    η = ((Real.sin ((k-1)*π / l) / (2 * Real.cos (π/l) * Real.sin (k*π / l)) : ℝ) : ℂ) ∧
    0 < η ∧
    ∃ (s : A → A) (tr : A →ₗ[ℂ] ℂ),
      (∀ r : A → A, (Function.Bijective r ∧ (∀ x y, r (x+y) = r x + r y) ∧
        (∀ (c : ℂ) x, r (c • x) = conj c • r x) ∧ (∀ x y, r (x*y) = r y * r x) ∧
        ∀ n (i : Fin (n-1)), r (toLimit _ _ n (T _ _ i)) * toLimit _ _ n (T _ _ i) = 1 ∧
          toLimit _ _ n (T _ _ i) * r (toLimit _ _ n (T _ _ i)) = 1) ↔ r = s) ∧
      Function.Involutive s ∧
      (∀ n (i : Fin (n-1)), IsIdempotentElem (toLimit _ _ n (idem q i)) ∧
        s (toLimit _ _ n (idem q i)) = toLimit _ _ n (idem q i)) ∧
      (∀ f : A →ₗ[ℂ] ℂ, IsMarkovTrace q f ∧ f (toLimit _ _ 2 (idem q 0)) = η ↔ f = tr) ∧
      ∀ x, 0 ≤ tr (s x * x) := by
  have : NeZero l := ⟨by omega⟩
  obtain rfl : q = Wenzl.root l := hq.trans Wenzl.exp_eq_root
  have hk1 : 1 ≤ k := by omega
  have hl : 3 ≤ l := by omega
  have hone := Wenzl.one_add_root_ne_zero (l := l) hl
  have hu := Wenzl.root_mul_conj (l := l)
  let s := limitStarAnti _ hone (Or.inr hu)
  let := limitStarRing _ hone (Or.inr hu)
  have := limitStarModule hone (Or.inr hu)
  have hv : Function.Involutive s := star_involutive
  refine ⟨hone, Wenzl.root_pow_ne_one hk1 hkl, ?_, Wenzl.eta_pos hk hkl,
    s, Wenzl.limitTrace hl hk1 hkl, ?_, hv, ?_, Wenzl.limitTrace_iff hl hk1 hkl,
    Wenzl.limit_trace_nonneg hl hk1 hkl⟩
  · rw [Wenzl.eta_eq_sin hl hk1 hkl, Nat.cast_sub hk1, Nat.cast_one]
    simp only [mul_comm π]
  · intro r
    refine ⟨fun h => limitStarAnti_unique hone hu r h.1.2 h.2.1 h.2.2.1 h.2.2.2.1
      (fun n i => (h.2.2.2.2 n i).1), ?_⟩
    rintro rfl
    refine ⟨hv.bijective, star_add, star_smul, star_mul, fun n i => ?_⟩
    unfold s
    rw [limitStarAnti_toLimit, starAnti_T, ← map_mul, ← map_mul, starGen_mul_T _ hone hu,
      T_mul_starGen hone hu, map_one]
    exact ⟨rfl,rfl⟩
  · intro n i
    exact ⟨by rw [IsIdempotentElem, ← map_mul, idem_mul_idem_self hone],
      by unfold s; rw [limitStarAnti_toLimit, starAnti_idem]⟩

end CatLib.HeckeAlgebra
