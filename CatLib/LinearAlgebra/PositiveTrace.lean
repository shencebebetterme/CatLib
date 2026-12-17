/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionRing.BasedExamples
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Idempotents and nilpotence in algebras with positive trace -/

@[expose] public section
namespace CatLib.IsPositiveTrace

variable {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
  {t : A →ₗ[ℂ] ℂ} (ht : IsPositiveTrace t)

/-- Positivity of the trace detects zero from the algebra-valued square. -/
theorem eq_zero_of_star_mul_self (ht : IsPositiveTrace t) {x : A} (h : star x * x = 0) : x = 0 := by
  by_contra hn
  obtain ⟨r, hr, eq⟩ := ht.2.2 (star x) (by simpa using hn)
  rw [star_star, h, map_zero] at eq
  exact hr.ne' (Complex.ofReal_eq_zero.mp eq.symm)

variable [FiniteDimensional ℂ A]

include ht in
/-- An idempotent has the same trace as a self-adjoint projection onto its image.
The self-adjoint element `e + star e - 1` intertwines the two idempotents. -/
private theorem exists_projection {e : A} (he : IsIdempotentElem e) :
    ∃ p : A, star p = p ∧ p * p = p ∧ p * e = e ∧ e * p = p := by
  classical
  let s := e + star e - 1
  have hs : star s = s := by simp [s, add_comm]
  have es : e * s = e * star e := by simp [s, mul_sub, mul_add, he.eq]
  have est : star e * s = star e * e := by
    have hh := congrArg star he.eq
    simp only [star_mul] at hh
    simp [s, mul_sub, mul_add, hh]
  have se : s * e = star e * s := by simp [s, sub_mul, add_mul, he.eq, est]
  have inj : Function.Injective (LinearMap.mulLeft ℂ s) := by
    apply (LinearMap.ker_eq_bot).mp
    rw [LinearMap.ker_eq_bot']
    intro x hx
    change s * x = 0 at hx
    have hex : e * x = 0 := by
      apply ht.eq_zero_of_star_mul_self
      calc
        star (e * x) * (e * x) = star x * ((star e * e) * x) := by simp [star_mul, mul_assoc]
        _ = 0 := by rw [← est, mul_assoc, hx, mul_zero, mul_zero]
    have hstar : star e * x = x := by
      simpa [s, sub_mul, add_mul, hex, sub_eq_zero] using hx
    apply ht.eq_zero_of_star_mul_self
    calc
      star x * x = star (e * x) * x := by rw [star_mul, mul_assoc, hstar]
      _ = 0 := by simp [hex]
  have bij := LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := LinearMap.mulLeft ℂ s) rfl
  obtain ⟨u, hu⟩ := IsUnit.isUnit_iff_mulLeft_bijective.mpr ⟨inj, bij.mp inj⟩
  let v : A := ↑u⁻¹
  have sv : s * v = 1 := by rw [← hu]; exact u.mul_inv
  have vs : v * s = 1 := by rw [← hu]; exact u.inv_mul
  have vst : star v = v := by
    have h := congrArg star sv
    simp only [star_mul, hs, star_one] at h
    calc
      star v = star v * (s * v) := by rw [sv, mul_one]
      _ = v := by rw [← mul_assoc, h, one_mul]
  have ve : v * star e = e * v := by
    calc
      _ = v * (star e * s) * v := by rw [mul_assoc v, mul_assoc (star e), sv, mul_one]
      _ = _ := by rw [← se, ← mul_assoc v, vs, one_mul]
  have pe : (e * v) * e = e := by
    have se' : s * star e = e * s := by
      rw [es]
      simpa only [star_mul, star_star, hs] using congrArg star es
    have ve' : v * e = star e * v := by
      calc
        _ = v * (e * s) * v := by rw [mul_assoc v, mul_assoc e, sv, mul_one]
        _ = _ := by rw [← se', ← mul_assoc v, vs, one_mul]
    rw [mul_assoc, ve', ← mul_assoc, ← es, mul_assoc, sv, mul_one]
  refine ⟨e * v, by simpa [star_mul, vst] using ve, ?_, pe, ?_⟩
  · rw [← mul_assoc, pe]
  · rw [← mul_assoc, he.eq]

include ht in
/-- EGNO 3.7.4. The trace of every nonzero idempotent is strictly positive real. -/
theorem positive_of_idempotent {e : A} (he : IsIdempotentElem e) (hne : e ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ t e = (r : ℂ) := by
  obtain ⟨p, hp, hpp, hpe, hep⟩ := ht.exists_projection he
  have hn : p ≠ 0 := fun h => hne (by simpa [h] using hpe.symm)
  obtain ⟨r, hpos, hr⟩ := ht.2.2 p hn
  rw [hp, hpp] at hr
  exact ⟨r, hpos, by rw [← hpe, ht.1, hep, hr]⟩

/-- In a finite-dimensional commutative algebra, the positive powers of a
nonnilpotent element generate an ideal containing a nonzero idempotent. -/
private theorem exists_idempotent_multiple {R : Type*} [CommRing R] [Algebra ℂ R]
    [FiniteDimensional ℂ R] (x : R) (hn : ¬ IsNilpotent x) :
    ∃ y : R, x * y ≠ 0 ∧ IsIdempotentElem (x * y) := by
  let : IsArtinianRing R := isArtinian_of_tower ℂ inferInstance
  obtain ⟨n, b, hb⟩ := IsArtinian.exists_pow_succ_smul_dvd x (1 : R)
  have h : x ^ n * (x * b) = x ^ n := by simpa [pow_succ, smul_eq_mul, mul_assoc] using hb
  have stable (m : ℕ) : x ^ n * (x * b) ^ m = x ^ n := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ← mul_assoc, ih, h]
  let q := (x * b) ^ (n + 1)
  have split : q = x ^ n * (x * b ^ (n + 1)) := by dsimp [q]; ring
  have hq := stable (n+1)
  change x ^ n * q = x ^ n at hq
  refine ⟨b * (x * b) ^ n, ?_⟩
  rw [show x * (b * (x * b) ^ n) = q by dsimp [q]; ring]
  refine ⟨fun e => hn ⟨n, by simpa [e] using hq.symm⟩, ?_⟩
  change q * q = q
  calc
    _ = (x ^ n * q) * (x * b ^ (n + 1)) := by
      conv_lhs => lhs; rw [split]
      ring
    _ = q := by rw [hq, ← split]

include ht in
/-- EGNO 3.7.6. If the positive trace vanishes on every positive power of
`a`, then `a` is nilpotent. -/
theorem isNilpotent_of_trace_powers {a : A} (h : ∀ n : ℕ, t (a ^ (n+1)) = 0) :
    IsNilpotent a := by
  classical
  let R := Algebra.adjoin ℂ ({a} : Set A)
  let x : R := ⟨a, Algebra.self_mem_adjoin_singleton ℂ a⟩
  by_contra hn
  have hnx : ¬ IsNilpotent x := fun ⟨n, e⟩ => hn ⟨n, congrArg Subtype.val e⟩
  obtain ⟨y, hne, he⟩ := exists_idempotent_multiple x hnx
  have hne' : a * y.val ≠ 0 := fun e => hne (Subtype.ext e)
  obtain ⟨r, hr, htr⟩ := ht.positive_of_idempotent
    (show IsIdempotentElem (a * y.val) from congrArg Subtype.val he.eq) hne'
  have hy := y.property
  change y.val ∈ Algebra.adjoin ℂ {a} at hy
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
  obtain ⟨P, hP⟩ := hy
  have van (Q : Polynomial ℂ) : t (a * Polynomial.aeval a Q) = 0 := by
    induction Q using Polynomial.induction_on' with
    | add f g hf hg => simp [mul_add, hf, hg]
    | monomial n c =>
      rw [Polynomial.aeval_monomial, ← Algebra.smul_def, mul_smul_comm, ← pow_succ', map_smul, h, smul_zero]
  change Polynomial.aeval a P = y.val at hP
  rw [← hP, van] at htr
  exact hr.ne' (Complex.ofReal_eq_zero.mp htr.symm)

omit [FiniteDimensional ℂ A] in
/-- A self-adjoint nilpotent is zero. Repeated squaring reduces to positivity
of `star x * x`. -/
private theorem selfAdjoint_nilpotent_eq_zero (ht : IsPositiveTrace t) {x : A}
    (hs : star x = x) (hn : IsNilpotent x) : x = 0 := by
  obtain ⟨n, hn⟩ := hn
  have recover (j : ℕ) (h : x ^ (2 ^ j) = 0) : x = 0 := by
    induction j with
    | zero => simpa using h
    | succ j ih =>
      apply ih
      apply ht.eq_zero_of_star_mul_self
      rw [star_pow, hs, ← pow_two, ← pow_mul]
      exact (pow_succ 2 j) ▸ h
  exact recover n (pow_eq_zero_of_le (Nat.le_of_lt (Nat.lt_two_pow_self (n := n))) hn)

/-- The Jacobson radical vanishes in a finite-dimensional complex algebra
with a positive trace, so the algebra is semisimple (EGNO 3.7.3). -/
theorem isSemisimpleRing (ht : IsPositiveTrace t) : IsSemisimpleRing A := by
  let : IsArtinianRing A := isArtinian_of_tower ℂ (inferInstance : IsArtinian ℂ A)
  apply IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr
  apply eq_bot_iff.mpr
  intro x hx
  have hb : star x * x ∈ Ring.jacobson A := (Ring.jacobson A).mul_mem_left _ hx
  obtain ⟨n, hn⟩ := IsSemiprimaryRing.isNilpotent (R := A)
  have hz := Ideal.pow_mem_pow hb n
  rw [hn] at hz
  exact ht.eq_zero_of_star_mul_self (ht.selfAdjoint_nilpotent_eq_zero
    (by simp) ⟨n, hz⟩)

end CatLib.IsPositiveTrace
