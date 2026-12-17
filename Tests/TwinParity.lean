/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 17:24:37 +08:00
-/
import CatLib.GroupTheory.ParityCocycle
import CatLib.Models.GradedVec.Twist.TwinMaximality
import Mathlib.Algebra.Group.TypeTags.Finite

/-! Both counts of Corollary II.12 of *Twin Algebras* for the two parity associators.
The subgroup interval is `[1,C₂]` in each case. Changing `ω(g,g,g)` from `1` to
`-1` obstructs the second Lagrangian extension, where `g` is the odd element. -/

noncomputable section
namespace CatLib.Tests.TwinParity
open CategoryTheory FusionCenter TwistedEtaleDatum
attribute [local instance] centerRigid FusionCategory.center
abbrev G := Multiplicative (ZMod 2)

/-- The odd triple is the only one on which `ω` can differ from 1. -/
theorem normalized (ε : ℂˣ) : IsNormalizedAssociator (parityAssociator ε) := by
  constructor <;> intro a b <;> simp [parityAssociator]

private theorem trivial_degree (a : (⊥ : Subgroup G)) : a.val = 1 := a.property

/-- The parity datum `H = C₂`, `F = 1`, `γ = R = 1`. -/
def datum (ε : ℂˣ) : TwistedEtaleDatum (parityAssociator ε) where
  H := ⊤
  F := ⊥
  le := bot_le
  normal x a := by simp [trivial_degree a]
  γ _ _ := 1
  assoc a b c := by simp [trivial_degree a, (normalized ε).left]
  R _ _ := 1
  action x y a b _ := by
    simp [doubleTheta, trivial_degree a, (normalized ε).left, (normalized ε).middle,
      (normalized ε).right]
  product x a b c d _ _ := by
    simp [conjugationCochain, trivial_degree a, trivial_degree b, (normalized ε).left,
      (normalized ε).middle]
  comm _ _ _ _ := by simp

/-- The subgroup interval `[1,C₂]` has no interior element. -/
theorem subLagrangian {ε : ℂˣ} (h : IsAssociatorCocycle (parityAssociator ε)) :
    (datum ε).IsSubLagrangian h (normalized ε) := by
  let : Fact (Nat.card G).Prime := ⟨by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
    exact Nat.prime_two⟩
  apply ((datum ε).subLagrangian_iff h (normalized ε)).mpr
  exact ⟨bot_ne_top, fun K _ _ => K.eq_bot_or_eq_top_of_prime_card⟩

/-- Even for a cochain with no normalization imposed, `g² = 1` gives
`ψ(g,g) ψ(1,g) = ε ψ(g,g) ψ(g,1)`. The two unit values agree. -/
theorem odd_triple {ε : ℂˣ} {ψ : (datum ε).H → (datum ε).H → ℂˣ}
    (hψ : IsSubgroupAlgebraCochain (parityAssociator ε) (datum ε).H ψ) : ε = 1 := by
  let g : (datum ε).H := ⟨Multiplicative.ofAdd (1 : ZMod 2), Subgroup.mem_top _⟩
  have square : g*g = 1 := Subtype.ext (show (Multiplicative.ofAdd (1 : ZMod 2) : G) *
      Multiplicative.ofAdd (1 : ZMod 2) = 1 by decide)
  have units : ψ 1 g = ψ g 1 := by
    apply mul_left_cancel (a := (ψ 1 1)⁻¹)
    rw [hψ.left_unit, hψ.right_unit, (normalized ε).left, (normalized ε).middle, inv_one]
  have odd : parityAssociator ε g.val g.val g.val = ε := by simp [parityAssociator, g]
  have e := hψ g g g
  rw [square, units, odd] at e
  exact mul_right_cancel (e.symm.trans (one_mul _).symm)

private theorem plus : IsAssociatorCocycle (parityAssociator (1 : ℂˣ)) :=
  parityAssociator_isCocycle _ (by simp)

private theorem minus : IsAssociatorCocycle (parityAssociator (-1 : ℂˣ)) :=
  parityAssociator_isCocycle _ (by simp)

/-- For `ω = 1` the constant cochain `ψ = 1` gives the second class. -/
theorem count_plus :
    (lagrangianExtensions ℂ ((datum 1).algebra plus (normalized 1))).ncard = 2 := by
  apply ((subLagrangian plus).count _ _ _).2.mpr
  refine ⟨fun _ _ => 1, ?_, ?_, ?_⟩
  · intro a b c
    simp [parityAssociator]
  · intro a b ha hb
    rw [(datum 1).mulCoeff_of_mem ha hb]
    rfl
  · intro t a b ha _
    rw [(datum 1).transportCoeff_of_mem t.property ha, div_one]
    rfl

/-- For `ω(g,g,g) = -1` no cochain on `C₂` can trivialize the associator. -/
theorem count_minus :
    (lagrangianExtensions ℂ ((datum (-1)).algebra minus (normalized (-1)))).ncard = 1 := by
  have c := (subLagrangian minus).count _ _ _
  refine c.1.resolve_right fun two => ?_
  obtain ⟨ψ,hψ,_⟩ := c.2.mp two
  have e : (-1 : ℂ) = 1 := congrArg Units.val (odd_triple hψ)
  norm_num at e

#print axioms subLagrangian
#print axioms odd_triple
#print axioms count_plus
#print axioms count_minus
end CatLib.Tests.TwinParity
