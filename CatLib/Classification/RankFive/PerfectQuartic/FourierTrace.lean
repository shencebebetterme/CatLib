/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:08:42 +08:00
-/
module

public import CatLib.Classification.RankFive.PerfectQuartic.Conductors

/-! # Fourier inversion at the identity of a quartic Galois group

The sum of all Fourier coefficients is four times the value at the
identity. Bounding the three nontrivial coefficients in the joint
direction gives an upper bound on the trivial coefficient.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.PerfectQuartic
open CongruenceProjection QuarticTrace FiniteFourier Finset
open scoped Classical

variable {G : Type*} [CommGroup G] [Fintype G] (card : Fintype.card G = 4)
    {N : ℕ} [NeZero N] (π : (ZMod N)ˣ →* G) (onto : Function.Surjective π)
    (even : π (-1) = 1)

local notation "L" => (G →* ℂˣ)
local notation "χ" η => (MulChar.ofUnitHom (MonoidHom.comp η π) : DirichletCharacter ℂ N)

include card onto even in
theorem trace_upper (x y : G → ℂ)
    (sharp : ‖y 1‖ ≤ (x 1).re + 2*Real.sqrt (x 1).re)
    (joint : ∀ η : L, let ψ : DirichletCharacter ℂ N := χ η
      Real.sqrt ψ.conductor * ‖2 * (∑ g, (η g:ℂ)*x g) + 1 * (∑ g, (η g:ℂ)*y g)‖ ≤
        jointNumerator ψ.conductor (ψ.primitiveCharacter 2) 2 1) :
    2*(∑ g, (x g).re) + ∑ g, (y g).re ≤ 11/5 + 12*(x 1).re + 8*Real.sqrt (x 1).re := by
  let := finite_dual G
  let := Fintype.ofFinite L
  let F (η : L) : ℂ := 2 * (∑ g, (η g:ℂ)*x g) + 1 * (∑ g, (η g:ℂ)*y g)
  have each (η : L) (hη : η ∈ univ.erase (1 : L)) :
      -(F η).re ≤ quarticBound (DirichletCharacter.conductor (χ η)) := by
    let ψ : DirichletCharacter ℂ N := χ η
    have four (u) : (ψ.toUnitHom u)^4 = 1 := by
      rw [pull_unit π η, ← map_pow, ← card, pow_card_eq_one, map_one]
    have c := joint_quartic ψ (pull_even π even η) four (pull_moves π onto (mem_erase.mp hη).1)
    apply ((neg_le_abs (F η).re).trans (Complex.abs_re_le_norm _)).trans
    have pos := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero ψ.conductor_ne_zero))
    exact le_of_mul_le_mul_left ((joint η).trans c) pos
  have estimates := (sum_le_sum each).trans (sum_bound π onto even card)
  rw [sum_neg_distrib] at estimates
  have main : (F 1).re = 2*(∑ g, (x g).re) + ∑ g, (y g).re := by
    simp [F, Complex.mul_re, Complex.re_sum]
  have total := sum_erase_add univ (fun η => (F η).re) (mem_univ (1 : L))
  rw [main] at total
  have eval : (∑ η : L, (F η).re) = 4*(2*(x 1).re+(y 1).re) := by
    rw [← Complex.re_sum]
    simp only [F, sum_add_distrib, ← mul_sum, sum_fourier, card]
    norm_num [Complex.mul_re]
    ring
  linarith only [total, eval, estimates, sharp, Complex.re_le_norm (y 1)]

end CatLib.RankFive.PerfectQuartic
