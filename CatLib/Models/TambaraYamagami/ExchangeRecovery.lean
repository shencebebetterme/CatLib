/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:33:44 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.Exchange

/-! # Recovering the exchange parameters from the two hexagons

In the standard basis, a group label acts by the given bicharacter on
other group labels. The inverse exchange obeys the same condition. This
forces the radical to contain all doubles. After ruling out nonzero
doubles, we recover the refinement from the mixed sector and the square
root from the vacuum component of the duality square. -/

@[expose] public section
noncomputable section
namespace CatLib.TambaraYamagami
open Label FSymbol Bicharacter IsSymmetricBicharacter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    {χ : A → A → ℂˣ} {τ : ℂ} [IsParameterPair χ τ]
    {R R' : Label A → Label A → Label A → ℂ}

local notation "g" => Label.grp
local notation "m" => Label.duality

namespace HexagonRows

variable (h : HexagonRows χ τ R) (hi : IsInverseBraiding allowed R R')
include h hi
omit [IsParameterPair χ τ] in
theorem group (a b : A) : R (g a) (g b) (g (a+b)) = χ a b := by
  have nz : R (g a) m m ≠ 0 := left_ne_zero_of_mul (by rw [hi]; simp [allowed])
  exact mul_left_cancel₀ nz ((h.gmg a b).symm.trans (mul_comm ..))

theorem exponent (h' : HexagonRows χ τ R') (a : A) : a+a=0 := by
  apply IsNondegenerateBicharacter.eq_zero_of_forall_eq_one (χ:=χ)
  intro b
  apply Units.ext
  have w := hi (g a) (g b) (g (a+b))
  have e : R' (g b) (g a) (g (a+b)) = χ a b := by
    rw [add_comm a b,h'.group (hi.symm allowed_symm),IsSymmetricBicharacter.symm (χ:=χ)]
  rw [h.group hi,e] at w
  simpa [allowed,map_add_left (χ:=χ)] using w

omit hi [DecidableEq A] in
private theorem gauss :
    R m m (g 0) ^ 2 = τ * (∑ y, R m (g y) m) := by
  have w := h.mmm 0 0
  simp only [map_zero_left (χ:=χ),map_zero_right (χ:=χ),inv_one,Units.val_one,mul_one,
    ← Finset.sum_mul,← Finset.mul_sum] at w
  apply mul_right_cancel₀ (IsParameterPair.tau_ne_zero (χ:=χ) (τ:=τ))
  rw [w]
  ring

/-- The right mixed entries form a quadratic refinement. The remaining
diagonal entries are forced by the mixed row with vacuum output. -/
private theorem partial_exchange (h' : HexagonRows χ τ R') :
    ∃ p : BraidingParameter χ τ,
      (∀ a, R m (g a) m = p.q.val a) ∧ (∀ a, R m m (g a) = p.α / p.q.val a) := by
  let q (a : A) : ℂˣ := Units.mk0 (R m (g a) m)
    (left_ne_zero_of_mul (by rw [hi]; simp [allowed]))
  have hq : Refines χ q := by
    intro a b
    apply Units.ext
    change R m (g (a+b)) m = (χ a b : ℂ) * (R m (g a) m * R m (g b) m)
    rw [h.mgg]
    ring
  let p : BraidingParameter χ τ := ⟨h.exponent hi h',⟨q,hq⟩,R m m (g 0),h.gauss⟩
  refine ⟨p,fun _ => rfl,fun a => ?_⟩
  have e := h.mgm a 0
  rw [add_zero,← p.diagonal a,Units.val_pow_eq_pow_val,pow_two] at e
  apply (eq_div_iff (Units.ne_zero (p.q.val a))).mpr
  apply mul_left_cancel₀ (Units.ne_zero (p.q.val a))
  rw [mul_comm (R m m _),← mul_assoc]
  exact e

/-- In the standard Tambara–Yamagami basis the two hexagons have precisely
the exchanges of the quadratic parameters as their solutions. -/
theorem existsUnique_exchange (h' : HexagonRows χ τ R')
    (hz : ∀ a b c, ¬allowed a b c → R a b c = 0) :
    ∃! p : BraidingParameter χ τ, R = p.exchange := by
  obtain ⟨p,hq,ht⟩ := h.partial_exchange hi h'
  obtain ⟨p',hq',ht'⟩ := h'.partial_exchange (hi.symm allowed_symm) h
  have pair (a : A) : p.α / (p.q.val a : ℂ) * (p'.α / (p'.q.val a : ℂ)) = 1 := by
    rw [← ht,← ht',hi]
    simp [allowed]
  have one : p.α * p'.α = 1 := by
    simpa [p.q.property.zero,p'.q.property.zero] using pair 0
  have left (a : A) : R (g a) m m = p.q.val a := by
    apply mul_right_cancel₀ (Units.ne_zero (p'.q.val a))
    have e := pair a
    rw [div_mul_div_comm,one,div_eq_iff (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)),
      one_mul] at e
    rw [← e,← hq',hi]
    simp [allowed]
  have he : R = p.exchange := by
    funext a b c
    by_cases ok : allowed a b c
    · cases a <;> cases b <;> cases c <;> simp [allowed] at ok <;> subst_vars <;>
        simp [BraidingParameter.exchange,h.group hi,left,hq,ht]
    · rw [hz _ _ _ ok,p.exchange_zero ok]
  refine ⟨p,he,fun p' hp' => p'.ext_of_eigenvalues fun a => ?_⟩
  rw [← hp',← he]

end HexagonRows

theorem existsUnique_exchange (h : HexagonForward (fSymbol χ τ) R)
    (h' : HexagonForward (fSymbol χ τ) R') (hi : IsInverseBraiding allowed R R')
    (hz : ∀ a b c, ¬allowed a b c → R a b c = 0) :
    ∃! p : BraidingParameter χ τ, R = p.exchange :=
  (hexagon_iff_rows.mp h).existsUnique_exchange hi (hexagon_iff_rows.mp h') hz

end CatLib.TambaraYamagami
