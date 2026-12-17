/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:57:53 +08:00
-/
module

public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Basic.Complex.Basic

/-! # Total positivity of algebraic elements -/

@[expose] public section

namespace CatLib

/-- The algebraic numbers in `k` form the relative algebraic closure of ℚ. Such an
element `x` is totally positive (§7.21.13) if its image under every complex embedding
of this subfield is a strictly positive real number. -/
def IsTotallyPositiveAlgebraic {k : Type*} [Field k] [CharZero k] (x : k) : Prop :=
  ∃ h : x ∈ algebraicClosure ℚ k, ∀ e : algebraicClosure ℚ k →ₐ[ℚ] ℂ,
    ∃ t : ℝ, 0 < t ∧ e ⟨x, h⟩ = (t : ℂ)

/-- Dividing a totally positive algebraic element by a positive natural
number preserves total positivity. -/
theorem IsTotallyPositiveAlgebraic.div_natCast {k : Type*} [Field k] [CharZero k] {x : k}
    (h : IsTotallyPositiveAlgebraic x) {n : ℕ} (hn : 0 < n) :
    IsTotallyPositiveAlgebraic (x/n) := by
  obtain ⟨mem,pos⟩ := h
  let K := algebraicClosure ℚ k
  have hq : x/n ∈ K := K.div_mem mem (K.natCast_mem n)
  refine ⟨hq,fun σ => ?_⟩
  obtain ⟨r,pr,eq⟩ := pos σ
  have q : (⟨x/n,hq⟩ : K) = (⟨x,mem⟩ : K) / (n : K) := rfl
  refine ⟨r/n,div_pos pr (Nat.cast_pos.mpr hn),?_⟩
  rw [q,map_div₀,map_natCast,eq,Complex.ofReal_div,Complex.ofReal_natCast]

end CatLib
