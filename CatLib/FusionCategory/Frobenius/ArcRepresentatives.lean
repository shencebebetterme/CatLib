/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 09:06:10 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ArcNumerators

/-! # Representing integral jets after clearing one denominator -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Affine.Jets
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open Polynomial
open scoped nonZeroDivisors
variable {J k L S E : Type} [Field k] [Field L] [CommRing S] [CommRing E] {p n : ℕ}
local notation "R₀" => MvPolynomial J k
variable {w : J → ℕ} {i : MvPolynomial J k →+* S} {s : S} {b D : MvPolynomial J k}
    {P : Polynomial (MvPolynomial J k)}

theorem mapped_equality {q : ℕ} {f g : S[X]} (h : cut q f = cut q g) (y : S →+* E) :
    cut q (f.map y) = cut q (g.map y) := by
  apply cut_eq.mpr
  intro j hj
  rw [coeff_map,coeff_map,cut_eq.mp h _ hj]

theorem reflect_equality {q : ℕ} {f g : S[X]} {y : S →+* E} (hy : Injective y)
    (h : cut q (f.map y) = cut q (g.map y)) : cut q f = cut q g := by
  apply cut_eq.mpr
  intro j hj
  apply hy
  rw [← coeff_map,← coeff_map,cut_eq.mp h _ hj]

variable [Fact p.Prime] [CharP L p] [Algebra (MvPolynomial J k) L]
    {τ : L →+* Truncated L (p^n)}

theorem represent (hp : 0 < p)
    (inj : Injective (algebraMap R₀ L))
    (t : ∀ a, τ (algebraMap R₀ L a) = cut (p^n) (arc p w (algebraMap R₀ L) a))
    (r : ∀ x, reduce (pow_pos hp n) (τ x) = x)
    (nz : b ≠ 0) (h : eval₂ i (s^(p^n)) P = i b ^ (p^n) * s)
    (coeffs : ∀ j < p^n, Clears i D (b^(p^n)) ((numerator p n w i s P).coeff j)) :
    ∃ (m : ℕ) (a : S[X]), ∀ y : S →+* L, y.comp i = algebraMap R₀ L →
      cut (p^n) (a.map y) = ct (p^n) (algebraMap R₀ L D ^ m) * τ (y s) := by
  obtain ⟨m,a,ha⟩ := clear_truncation coeffs
  refine ⟨m,a,fun y he => ?_⟩
  have u : aeval ((y s)^(p^n)) P = algebraMap R₀ L b ^ (p^n) * y s := by
    rw [aeval_def,← he,← map_pow,← hom_eval₂,h,map_mul,map_pow]
    rfl
  have c := mapped_equality ha y
  rw [Polynomial.map_mul,Polynomial.map_mul,map_C,map_C,
      ← RingHom.comp_apply y i,he,map_pow (algebraMap R₀ L),map_pow y,← RingHom.comp_apply y i,he,
      map_mul (cut _),map_mul (cut _),numerator_image hp y he t r u] at c
  have unit : IsUnit (ct (p^n) (algebraMap R₀ L b ^ (p^n))) :=
    (pow_ne_zero _ ((map_ne_zero_iff _ inj).mpr nz)).isUnit.map _
  apply unit.mul_left_cancel
  rw [mul_left_comm]
  exact c

end CatLib.Frobenius.External.Companion.Affine.Jets
