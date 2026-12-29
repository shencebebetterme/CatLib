/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:25:31 +08:00
-/
module

public import CatLib.NumberTheory.QuadraticCharacterConductor
public import CatLib.NumberTheory.QuadraticCyclotomicCharacter

/-! # The real character of conductor eight

An even nontrivial character factoring through the units modulo eight
has kernel the two signs. An integral square root transforming by that
character is an integer multiple of √2. These are the two exceptional
cases in the quartic Fourier estimates.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuadraticCharacter
open DirichletCharacter ZMod

variable {N : ℕ}

/-- For a nontrivial even character of conductor eight, a unit has
trivial character if and only if it reduces to a sign modulo eight. -/
theorem kernel_eight (χ : DirichletCharacter ℂ N) (even : χ.Even)
    (eight : χ.conductor = 8) (d : 8 ∣ N) (moves : ∃ u, χ.toUnitHom u ≠ 1)
    (u : (ZMod N)ˣ) :
    χ.toUnitHom u = 1 ↔ ZMod.unitsMap d u = 1 ∨ ZMod.unitsMap d u = -1 := by
  have factor : χ.FactorsThrough 8 := eight ▸ χ.factorsThrough_conductor
  let π := ZMod.unitsMap d
  let ψ := factor.χ₀.toUnitHom
  have h (v : (ZMod N)ˣ) : χ.toUnitHom v = ψ (π v) := by
    conv_lhs => rw [factor.eq_changeLevel]
    rw [changeLevel_toUnitHom]
    rfl
  have sign : ψ (-1) = 1 := by
    have hh : π (-1) = -1 := by ext; simp [π,ZMod.unitsMap]
    rw [← hh,← h]
    exact even.toUnitHom_eval_neg_one
  have units (a b : (ZMod 8)ˣ) :
      a = 1 ∨ a = -1 ∨ b = 1 ∨ b = -1 ∨ b = a ∨ b = -1 * a := by
    revert a b
    decide +kernel
  change χ.toUnitHom u = 1 ↔ π u = 1 ∨ π u = -1
  rw [h]
  constructor
  · intro one
    obtain ⟨v,hv⟩ := moves
    rw [h] at hv
    rcases units (π u) (π v) with a|a|b|b|b|b
    · exact Or.inl a
    · exact Or.inr a
    · exact (hv (by rw [b,map_one])).elim
    · exact (hv (by rw [b,sign])).elim
    · exact (hv (by rw [b,one])).elim
    · exact (hv (by rw [b,map_mul,sign,one,one_mul])).elim
  · rintro (a|a)
    · rw [a,map_one]
    · rw [a,sign]


variable [NeZero N]

/-- A quadratic Galois eigenvector of conductor eight with natural
square has square class two. -/
theorem twice_isSquare_of_eight
    (χ : DirichletCharacter ℂ N) (quad : χ.IsQuadratic) (even : χ.Even)
    (eight : χ.conductor = 8) {W : ℂ} {u : ℕ} (sq : W^2 = (u:ℂ))
    (act : ∀ τ : ℂ ≃ₐ[ℚ] ℂ, ∃ a : (ZMod N)ˣ,
      τ (stdAddChar (1:ZMod N)) = stdAddChar (a:ZMod N) ∧ τ W = χ a * W) :
    IsSquare (2*u) := by
  by_cases zero : u = 0
  · rw [zero,mul_zero]
    exact ⟨0,rfl⟩
  obtain ⟨m,b,mp,bp,delta,sf⟩ := Nat.sq_mul_squarefree_of_pos (Nat.pos_of_ne_zero zero)
  have eq : W^2 = ((b:ℂ) * Real.sqrt m)^2 := by
    rw [sq,mul_pow,← Complex.ofReal_pow,Real.sq_sqrt (by positivity),Complex.ofReal_natCast]
    exact_mod_cast delta.symm
  have radical (τ : ℂ ≃ₐ[ℚ] ℂ) : ∃ a : (ZMod N)ˣ,
      τ (stdAddChar (1:ZMod N)) = stdAddChar (a:ZMod N) ∧
      τ (Real.sqrt m:ℂ) = χ a * (Real.sqrt m:ℂ) := by
    obtain ⟨a,root,move⟩ := act τ
    refine ⟨a,root,mul_left_cancel₀ (show (b:ℂ) ≠ 0 by exact_mod_cast bp.ne') ?_⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with h|h
    · rw [h,map_mul,map_natCast] at move
      rw [move,mul_left_comm]
    · rw [h,map_neg,map_mul,map_natCast,mul_neg,neg_inj] at move
      rw [move,mul_left_comm]
  obtain ⟨⟨z,hz⟩,_⟩ := quadratic_conductor_arithmetic sf χ quad even radical
  rw [eight] at hz
  have rel : m * z.natAbs^2 = 8 := by
    apply (Nat.cast_injective : Function.Injective (Nat.cast : ℕ → ℤ))
    push_cast
    rw [sq_abs]
    exact hz.symm
  have zp : 0 < z.natAbs := Nat.pos_of_ne_zero fun nz => by rw [nz] at rel; simp at rel
  have ub : z.natAbs ≤ 2 := by nlinarith [Nat.mul_le_mul_right (z.natAbs^2) mp]
  rw [← delta]
  have cases : z.natAbs = 1 ∨ z.natAbs = 2 := by omega
  rcases cases with one|two
  · rw [one] at rel
    norm_num at rel
    refine ⟨4*b,?_⟩
    rw [rel]
    ring
  · rw [two] at rel
    norm_num at rel
    have eq : m = 2 := by omega
    refine ⟨2*b,?_⟩
    rw [eq]
    ring

end CatLib.QuadraticCharacter
