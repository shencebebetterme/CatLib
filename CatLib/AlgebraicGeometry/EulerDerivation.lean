/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:21:53 +08:00
-/
module

public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.Tactic.Ring

/-!
# Euler derivations and components of affine schemes

A derivation inducing the identity on `m / m²` acts by `n` on `mⁿ / mⁿ⁺¹`.
In characteristic zero an ideal `J ≤ m` with `D(J) ≤ mJ` vanishes in every
infinitesimal neighbourhood of `m`. Krull intersection then controls the components
through the point. This gives an algebraic route to the orbit argument in
Etingof, Nikshych and Ostrik, *On fusion categories*, §7.
-/

@[expose] public section

namespace CatLib.Affine

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]
  {m J : Ideal A} {D : Derivation k A A}

/-- An Euler derivation at `m` acts by the identity on the cotangent space `m / m²`. -/
def IsEulerAt (D : Derivation k A A) (m : Ideal A) : Prop :=
  ∀ a ∈ m, D a - a ∈ m ^ 2

/-- On the positive graded pieces of the `m`-adic filtration, `D` acts by the degree. -/
theorem IsEulerAt.graded (h : IsEulerAt D m) (n : ℕ) :
    ∀ a ∈ m ^ (n + 1), D a - ((n + 1 : ℕ) : A) * a ∈ m ^ (n + 2) := by
  induction n with
  | zero => simpa [IsEulerAt] using h
  | succ n ih =>
    intro z hz
    rw [pow_succ] at hz
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro a ha b hb
      have h₁ := Ideal.mul_mem_mul (ih a ha) hb
      have h₂ := Ideal.mul_mem_mul ha (h b hb)
      rw [← pow_succ] at h₁
      rw [← pow_add] at h₂
      rw [D.leibniz, smul_eq_mul, smul_eq_mul]
      convert! Ideal.add_mem _ h₁ h₂ using 1
      push_cast
      ring
    · intro a b ha hb
      rw [map_add, mul_add, add_sub_add_comm]
      exact Ideal.add_mem _ ha hb

variable [CharZero k]

/-- The ideal `J` vanishes to all orders if the Euler field maps `J` into `mJ`. -/
theorem IsEulerAt.le_pow (h : IsEulerAt D m) (hJ : J ≤ m)
    (hD : ∀ a ∈ J, D a ∈ m * J) (n : ℕ) : J ≤ m ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simpa using hJ
    | succ n =>
      intro a ha
      have hd : D a ∈ m ^ (n + 2) := by
        rw [pow_succ']
        exact (Ideal.mul_mono le_rfl ih : m * J ≤ m * m ^ (n + 1)) (hD a ha)
      have hn := Ideal.sub_mem _ hd (h.graded n a (ih ha))
      rw [sub_sub_cancel] at hn
      have hunit : ((n + 1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      have hmul := Ideal.mul_mem_left _ (algebraMap k A ((n + 1 : ℕ) : k)⁻¹) hn
      rwa [← map_natCast (algebraMap k A), ← mul_assoc, ← map_mul, inv_mul_cancel₀ hunit,
        map_one, one_mul] at hmul

/-- Any element vanishing to all orders at a proper ideal `m` lies in every prime below `m`. -/
theorem le_prime_of_le_all_pow [IsNoetherianRing A] (hm : m ≠ ⊤)
    (hJ : ∀ n : ℕ, J ≤ m ^ n) {q : Ideal A} (hq : q.IsPrime) (hqm : q ≤ m) : J ≤ q := by
  intro a ha
  obtain ⟨r, hr⟩ := (m.mem_iInf_smul_pow_eq_bot_iff a).mp (by
    rw [Submodule.mem_iInf]
    intro i
    rw [smul_eq_mul, ← Ideal.one_eq_top, mul_one]
    exact hJ i ha)
  have he : (1 - (r : A)) * a = 0 := by rw [sub_mul, one_mul, ← smul_eq_mul, hr, sub_self]
  refine (hq.mem_or_mem (he.symm ▸ q.zero_mem : (1 - (r : A)) * a ∈ q)).resolve_left ?_
  intro hq'
  apply hm
  apply m.eq_top_iff_one.mpr
  simpa using m.add_mem (hqm hq') r.property

/-- A prime ideal `J ≤ m` contracted by an Euler field is the unique minimal prime
through `m`. The stronger inclusion holds for every prime `q ≤ m`. -/
theorem IsEulerAt.le_prime [IsNoetherianRing A] (h : IsEulerAt D m) (hm : m ≠ ⊤)
    (hJ : J ≤ m) (hD : ∀ a ∈ J, D a ∈ m * J)
    {q : Ideal A} (hq : q.IsPrime) (hqm : q ≤ m) : J ≤ q :=
  le_prime_of_le_all_pow hm (h.le_pow hJ hD) hq hqm

end CatLib.Affine
