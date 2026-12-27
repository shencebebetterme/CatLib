/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 03:46:53 +08:00
-/
module

public import CatLib.NumberTheory.CodegreeNorm

/-! # Algebraic integers with denominators supported on a given integer

Membership in `integralAway d` is witnessed by an exponent `m` such that
`d ^ m * x` is integral. This gives a uniform nonunit test in every
coefficient subring, without choosing a number field.
-/

@[expose] public section
noncomputable section
namespace CatLib

/-- The algebra of complex numbers integral after inverting `d`. -/
def integralAway (d : ℕ) : Subalgebra ℤ ℂ where
  carrier := {x | ∃ m : ℕ, IsIntegral ℤ ((d : ℂ) ^ m * x)}
  zero_mem' := ⟨0,by simpa using (isIntegral_zero : IsIntegral ℤ (0 : ℂ))⟩
  one_mem' := ⟨0,by simpa using (isIntegral_one : IsIntegral ℤ (1 : ℂ))⟩
  algebraMap_mem' z := ⟨0,by simpa using (isIntegral_intCast (B := ℂ) (R := ℤ) z)⟩
  add_mem' := by
    rintro x y ⟨m,hx⟩ ⟨n,hy⟩
    have hd := isIntegral_natCast (R := ℤ) (B := ℂ) d
    refine ⟨m+n,?_⟩
    rw [show (d : ℂ) ^ (m+n) * (x+y) =
      d ^ n * (d ^ m * x) + d ^ m * (d ^ n * y) by ring]
    exact ((hd.pow n).mul hx).add ((hd.pow m).mul hy)
  mul_mem' := by
    rintro x y ⟨m,hx⟩ ⟨n,hy⟩
    refine ⟨m+n,?_⟩
    rw [pow_add,mul_mul_mul_comm]
    exact hx.mul hy

theorem mem_integralAway {x : ℂ} (d : ℕ) (h : IsIntegral ℤ x) : x ∈ integralAway d :=
  ⟨0,by simpa using h⟩

/-- For a finite set of elements integral away from `N`, one power `N^m`
clears all denominators simultaneously. -/
theorem uniform_power_of_finite_integralAway {N : ℕ} {s : Set ℂ} (hs : s.Finite)
    (h : ∀ x ∈ s, x ∈ integralAway N) :
    ∃ m : ℕ, ∀ x ∈ s, IsIntegral ℤ ((N : ℂ)^m * x) := by
  let := hs.fintype
  have den (x : s) : ∃ m : ℕ, IsIntegral ℤ ((N : ℂ)^m * (x : ℂ)) := h x.val x.property
  choose q hq using den
  let m := ∑ x : s, q x
  refine ⟨m,fun x hx => ?_⟩
  let y : s := ⟨x,hx⟩
  have le : q y ≤ m := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  rw [← Nat.sub_add_cancel le,pow_add,mul_assoc]
  exact ((isIntegral_natCast (R := ℤ) (B := ℂ) N).pow _).mul (hq y)

/-- A prime outside the denominator support is a nonunit in any such subring.
Indeed `p⁻¹ ∈ T` would imply `p ∣ d ^ m`. -/
theorem nonunit_of_le_integralAway {d p : ℕ} {T : Subalgebra ℤ ℂ}
    (sub : T ≤ integralAway d) (hp : p.Prime) (nd : ¬ p ∣ d) : ¬ IsUnit (p : T) := by
  intro u
  obtain ⟨y,e⟩ := u.exists_right_inv
  have hy : (p : ℂ) * (y : ℂ) = 1 := by simpa using congrArg T.val e
  obtain ⟨m,int⟩ := sub y.property
  have hd : (p : ℤ) ∣ ((d ^ m : ℕ) : ℤ) := by
    apply dvd_of_integral_div (by exact_mod_cast hp.ne_zero)
    rw [eq_inv_of_mul_eq_one_right hy] at int
    simpa [div_eq_mul_inv] using int
  apply nd
  apply hp.dvd_of_dvd_pow (n := m)
  exact_mod_cast hd

end CatLib
