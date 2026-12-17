/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:14:05 +08:00
-/
module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.Tactic.Ring

/-! # Derivations and the order of vanishing of nilpotents (EGNO 5.10.5) -/

@[expose] public section
namespace CatLib.HopfReduction

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

private theorem mem_of_nsmul [CharZero k] (I : Ideal A) (n : ℕ) {a : A}
    (h : (n+1) • a ∈ I) : a ∈ I := by
  apply ((I.restrictScalars k).smul_mem_iff
    (Nat.cast_ne_zero.mpr n.succ_ne_zero : ((n+1 : ℕ) : k) ≠ 0)).mp
  rw [Nat.cast_smul_eq_nsmul]
  exact h

/-- In characteristic zero, every derivation of a commutative algebra preserves
the nilradical. Differentiate `xⁿ a = 0` and induct on `n` modulo each prime. -/
theorem derivation_nilpotent [CharZero k] (D : Derivation k A A) {x : A}
    (hx : IsNilpotent x) : IsNilpotent (D x) := by
  rw [nilpotent_iff_mem_prime]
  intro P hP
  by_contra hd
  have aux (n : ℕ) (a : A) (h : x^n*a = 0) : a ∈ P := by
    induction n generalizing a with
    | zero => rw [pow_zero, one_mul] at h; exact h.symm ▸ P.zero_mem
    | succ n ih =>
      have e : x^n * (x * D a + (n+1) • (D x * a)) = 0 := by
        have z := congrArg D h
        rw [map_zero, D.leibniz, D.leibniz_pow, Nat.add_sub_cancel] at z
        simp only [smul_eq_mul, nsmul_eq_mul, pow_succ] at z ⊢
        exact (by ring : _ = x^n * x * D a + a * ((↑(n+1 : ℕ) : A) * (x^n * D x))).trans z
      have hxa := P.mul_mem_right (D a) ((nilpotent_iff_mem_prime.mp hx) P hP)
      exact (hP.mem_or_mem (mem_of_nsmul (k := k) P n
        ((P.add_mem_iff_right hxa).mp (ih _ e)))).resolve_left hd
  obtain ⟨n, hn⟩ := hx
  exact hP.ne_top (P.eq_top_iff_one.mpr (aux n 1 (by rwa [mul_one])))

variable (I : Ideal A) (D : Derivation k A A)

/-- A derivation acting by the identity on the cotangent space acts by the
integer `n` on the degree `n` piece of the associated graded algebra. -/
theorem euler_order (h : ∀ a ∈ I, D a - a ∈ I ^ 2) (n : ℕ) {x : A}
    (hx : x ∈ I ^ (n+1)) : D x - (n+1) • x ∈ I ^ (n+2) := by
  induction n generalizing x with
  | zero => simpa using h x (by simpa using hx)
  | succ n ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      have u : (D a - (n+1) • a) * b ∈ I ^ (n+2+1) := by
        rw [pow_succ]
        exact Ideal.mul_mem_mul (ih ha) hb
      have v : a * (D b - b) ∈ I ^ (n+1+2) := by
        rw [pow_add]
        exact Ideal.mul_mem_mul ha (h b hb)
      convert (I ^ (n+1+2)).add_mem u v using 1
      rw [D.leibniz]
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring
    · intro a b ha hb
      rw [map_add, smul_add, add_sub_add_comm]
      exact add_mem ha hb

/-- A nilpotent vanishes to all orders at any ideal admitting an Euler derivation. -/
theorem nilpotent_mem_pow [CharZero k] (h : ∀ a ∈ I, D a - a ∈ I ^ 2)
    (hI : nilradical A ≤ I)
    (hD : ∀ x : A, IsNilpotent x → D x ∈ nilradical A * I)
    (n : ℕ) {x : A} (hx : IsNilpotent x) : x ∈ I ^ (n+1) := by
  induction n generalizing x with
  | zero => simpa using hI (mem_nilradical.mpr hx)
  | succ n ih =>
    apply mem_of_nsmul (k := k) _ n
    have z := euler_order I D h n (ih hx)
    have hdx : D x ∈ I ^ (n+1+1) := by
      rw [pow_succ]
      have le : nilradical A ≤ I ^ (n+1) := fun y hy => ih (mem_nilradical.mp hy)
      exact mul_le_mul' le (le_refl I) (hD x hx)
    simpa only [sub_sub_cancel] using (I ^ (n+1+1)).sub_mem hdx z

/-- Krull intersection turns vanishing to all orders into vanishing on an open
neighborhood. The annihilator of `x` contains an element congruent to 1 modulo `I`. -/
theorem exists_annihilator [CharZero k] [IsNoetherianRing A]
    (h : ∀ a ∈ I, D a - a ∈ I ^ 2) (hI : nilradical A ≤ I)
    (hD : ∀ x : A, IsNilpotent x → D x ∈ nilradical A * I)
    {x : A} (hx : IsNilpotent x) : ∃ s : A, 1 - s ∈ I ∧ s * x = 0 := by
  have hx' : x ∈ (⨅ n : ℕ, I ^ n • ⊤ : Submodule A A) := by
    rw [Submodule.mem_iInf]
    rintro (_ | n)
    · simp
    · simpa using nilpotent_mem_pow I D h hI hD n hx
  obtain ⟨r, hr⟩ := (I.mem_iInf_smul_pow_eq_bot_iff x).mp hx'
  exact ⟨1 - r, by simp, by rw [sub_mul, one_mul, ← smul_eq_mul, hr, sub_self]⟩

end CatLib.HopfReduction
