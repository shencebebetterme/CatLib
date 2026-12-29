/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 18:40:12 +08:00
-/
module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Tactic.IntervalCases

/-! # Small conductors of even characters

The quadratic and faithful quartic Fourier modes in §3.5 of the rank-four
paper have conductor at least five and fifteen respectively.
-/
@[expose] public section
namespace CatLib
open DirichletCharacter
variable {k : Type*} [Field k]

private theorem even_primitive_values {N : ℕ} (χ : DirichletCharacter k N) (even : χ.Even) :
    (∀ u, χ.toUnitHom u=χ.primitiveCharacter.toUnitHom (ZMod.unitsMap χ.conductor_dvd_level u)) ∧
      χ.primitiveCharacter.toUnitHom (-1)=1 := by
  let ψ := χ.primitiveCharacter.toUnitHom
  have factor (u) : χ.toUnitHom u=ψ (ZMod.unitsMap χ.conductor_dvd_level u) := by
    conv_lhs => rw [←χ.changeLevel_primitiveCharacter]
    rw [changeLevel_toUnitHom]; rfl
  have neg : ZMod.unitsMap χ.conductor_dvd_level (-1) = -1 := by ext; simp [ZMod.unitsMap]
  have sign : ψ (-1)=1 := neg ▸ (factor (-1)).symm.trans even.toUnitHom_eval_neg_one
  exact ⟨factor,sign⟩

/-- A nontrivial even Dirichlet character has conductor at least five. -/
theorem five_le_even_conductor {N : ℕ} [NeZero N] (χ : DirichletCharacter k N)
    (even : χ.Even) (moves : ∃ u, χ.toUnitHom u≠1) : 5≤χ.conductor := by
  let c := χ.conductor
  obtain ⟨factor,sign⟩ := even_primitive_values χ even
  by_contra! small
  have small_mod (m : ℕ) (hp : 0<m) (hm : m<5) : ∀ u : (ZMod m)ˣ,u=1 ∨ u= -1 := by
    interval_cases m <;> decide +kernel
  obtain ⟨u,hu⟩ := moves
  apply hu
  rw [factor]
  rcases small_mod c (Nat.pos_of_ne_zero χ.conductor_ne_zero) small (ZMod.unitsMap χ.conductor_dvd_level u) with h|h
  · rw [h,map_one]
  · rw [h,sign]

/-- An even, nontrivial character of order two has conductor five or at
least eight. At levels six and seven every cube is a sign. -/
theorem five_or_eight_le_even_quadratic_conductor {N : ℕ} [NeZero N]
    (χ : DirichletCharacter k N) (even : χ.Even) (quad : ∀ u, (χ.toUnitHom u)^2 = 1)
    (moves : ∃ u, χ.toUnitHom u ≠ 1) : χ.conductor = 5 ∨ 8 ≤ χ.conductor := by
  have le := five_le_even_conductor χ even moves
  obtain ⟨factor,sign⟩ := even_primitive_values χ even
  by_contra! small
  have cubes (m : ℕ) (hm : 6 ≤ m) (hn : m < 8) :
      ∀ u : (ZMod m)ˣ, u^3 = 1 ∨ u^3 = -1 := by
    interval_cases m <;> decide +kernel
  obtain ⟨u,hu⟩ := moves
  have cube : (χ.toUnitHom u)^3 = 1 := by
    rw [factor, ← map_pow]
    rcases cubes χ.conductor (by omega) small.2 (ZMod.unitsMap χ.conductor_dvd_level u) with h | h
    · rw [h, map_one]
    · rw [h, sign]
  exact hu (by simpa only [pow_succ _ 2, quad, one_mul] using cube)

/-- A primitive nontrivial even character at five takes the value `−1`
at two. The level of the given imprimitive character need not be odd. -/
theorem primitive_two_of_conductor_five {N : ℕ} (χ : DirichletCharacter k N)
    (even : χ.Even) (moves : ∃ u, χ.toUnitHom u ≠ 1) (five : χ.conductor = 5) :
    χ.primitiveCharacter 2 = -1 := by
  obtain ⟨factor,sign⟩ := even_primitive_values χ even
  obtain ⟨u,hu⟩ := moves
  rw [factor] at hu
  suffices ∀ {n : ℕ}, n = 5 → ∀ ψ : DirichletCharacter k n, ψ.toUnitHom (-1) = 1 →
      ∀ v, ψ.toUnitHom v ≠ 1 → ψ 2 = -1 from
    this five χ.primitiveCharacter sign _ hu
  rintro _ rfl ψ hψ v move
  let z : (ZMod 5)ˣ := ZMod.unitOfCoprime 2 (by decide)
  have hz : (z:ZMod 5) = 2 := by decide +kernel
  have hsq : z^2 = -1 := by decide +kernel
  have eq : (ψ 2)^2 = 1 := by
    rw [← hz, ← MulChar.coe_toUnitHom, ← Units.val_pow_eq_pow_val, ← map_pow, hsq, hψ,
      Units.val_one]
  rcases sq_eq_one_iff.mp eq with one | neg
  · have hz' : ψ.toUnitHom z = 1 := Units.ext (by rw [MulChar.coe_toUnitHom, hz, one, Units.val_one])
    have all : ∀ t : (ZMod 5)ˣ, t = 1 ∨ t = -1 ∨ t = z ∨ t = (-1) * z := by decide +kernel
    apply False.elim
    apply move
    rcases all v with h | h | h | h <;> rw [h] <;> simp only [map_one, hψ, hz', map_mul, one_mul]
  · exact neg

/-- An even character of order four has conductor at least fifteen.
For every smaller positive modulus each thirtieth power of a unit is a sign. -/
theorem fifteen_le_even_quartic_conductor {N : ℕ} [NeZero N] (χ : DirichletCharacter k N)
    (even : χ.Even) (quartic : ∀ u, (χ.toUnitHom u)^4=1)
    (faithful : ∃ u, (χ.toUnitHom u)^2≠1) : 15≤χ.conductor := by
  let c := χ.conductor
  obtain ⟨factor,sign⟩ := even_primitive_values χ even
  by_contra! small
  have small_mod (m : ℕ) (hp : 0<m) (hm : m<15) :
      ∀ u : (ZMod m)ˣ,u^30=1 ∨ u^30= -1 := by
    interval_cases m <;> decide +kernel
  obtain ⟨u,hu⟩ := faithful
  have thirtieth : (χ.toUnitHom u)^30=1 := by
    rw [factor,←map_pow]
    rcases small_mod c (Nat.pos_of_ne_zero χ.conductor_ne_zero) small (ZMod.unitsMap χ.conductor_dvd_level u) with h|h
    · rw [h,map_one]
    · rw [h,sign]
  apply hu
  simpa only [show 30=4*7+2 by decide,pow_add,pow_mul,quartic,one_pow,one_mul] using thirtieth

end CatLib
