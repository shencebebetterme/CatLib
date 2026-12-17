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
