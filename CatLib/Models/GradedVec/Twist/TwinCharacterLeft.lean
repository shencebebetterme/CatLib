/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 17:16:52 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.TwinCharacterSections
public import CatLib.Models.GradedVec.Twist.TwinCharacterUnitary

/-! # The left-action form of the fixed-coset formula

In *Twin Algebras: Condensable Algebras beyond Anyons*, arXiv:2605.31602v2,
(II.18) uses left actions. For `d = y⁻¹ay` and `t = y⁻¹by` the summand is
`θ_d(t,y⁻¹) / θ_d(y⁻¹,b) · ε_t(d)`. Inverting the transport on each fixed
line gives this expression over any field, without an inner product.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory GradedVec TwistedGradedVec
open scoped Classical
set_option backward.isDefEq.respectTransparency false

section
variable {G A : Type*} [Group G] [CommGroup A] {ω : G → G → G → A}
    (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
local notation "θ" => doubleTheta ω

include h n in
/-- Changing from a frame `y` to its inverse transforms the transgression ratio
by `θ_a(y,t)/θ_a(b,y) = θ_d(t,y⁻¹)/θ_d(y⁻¹,b)` for commuting `a,b`. -/
theorem doubleTheta_frame_ratio {a b : G} (p : a*b=b*a) (y : G) :
    θ a y (rightConjugation y b) / θ a b y =
      θ (rightConjugation y a) (rightConjugation y b) y⁻¹ /
        θ (rightConjugation y a) y⁻¹ b := by
  have e₁ := doubleTheta_cocycle h a y (rightConjugation y b) y⁻¹
  have e₂ := doubleTheta_cocycle h a b y y⁻¹
  have e₃ := doubleTheta_cocycle h a y y⁻¹ b
  rw [← ConjugationAction.target_eq b y,
      show rightConjugation y b * y⁻¹ = y⁻¹*b by simp [rightConjugation, mul_assoc]] at e₁
  rw [rightConjugation_target p, mul_inv_cancel,
      show θ a b 1 = 1 by simp [doubleTheta, n.middle, n.right], mul_one] at e₂
  rw [mul_inv_cancel, show θ a 1 b = 1 by simp [doubleTheta, n.left, n.middle], mul_one] at e₃
  rw [← mul_div_mul_right_eq_div _ _ (θ a (b*y) y⁻¹), e₁, e₂, e₃, mul_div_mul_right_eq_div]

end

namespace TwistedEtaleDatum
universe u
variable {G k : Type u} [Group G] [Field k] {ω : G → G → G → kˣ}
    (P : TwistedEtaleDatum ω) (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)

/-- The contribution of `yH` to the character of the left action as in (II.18).
Only `y⁻¹ay ∈ F` and `y⁻¹by ∈ H` contribute. -/
def leftCosetWeight (a b y : G) : k :=
  let d := rightConjugation y a
  let t := rightConjugation y b
  if e : d ∈ P.F ∧ t ∈ P.H then
    ((doubleTheta ω d t y⁻¹ / doubleTheta ω d y⁻¹ b * P.ε ⟨t,e.2⟩ ⟨d,e.1⟩ : kˣ) : k)
  else 0

include h n in
/-- On a commuting pair the coefficient of the inverse action on the active line
`(a,yH)` is the reciprocal of the right coefficient, also when the latter is zero. -/
theorem leftCosetWeight_eq_inv {a b y : G} (p : a*b=b*a) (ha : P.active a y) :
    P.leftCosetWeight a b y = (P.cosetWeight a b y)⁻¹ := by
  unfold leftCosetWeight cosetWeight
  dsimp only
  by_cases hb : rightConjugation y b ∈ P.H
  · rw [dite_eq_left ⟨ha,hb⟩, ite_eq_left hb, ← doubleTheta_frame_ratio h n p,
      transition, P.transportCoeff_of_mem hb ha]
    let x : P.H := ⟨_,hb⟩
    let d : P.F := ⟨_,ha⟩
    have comm : x.val*d.val = d.val*x.val := by
      simpa only [map_mul] using congrArg (rightConjugation y) p.symm
    have eps : P.ε x d = (P.R x d)⁻¹ := by
      have e : (⟨x.val*d.val*x.val⁻¹,P.normal x d⟩ : P.F) = d :=
        Subtype.ext (show x.val*d.val*x.val⁻¹ = d.val by rw [comm, mul_inv_cancel_right])
      rw [ε, e]
    rw [eps, ← Units.val_mul, ← Units.val_inv_eq_inv_val]
    congr 1
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    rw [mul_assoc, mul_comm, mul_assoc]
  · rw [dite_eq_right (fun e => hb e.2), ite_eq_right hb, inv_zero]

variable [Fintype G]

/-- The diagonal coefficient of `r_b⁻¹` on a coset line is the reciprocal of
that of `r_b`, since translation permutes the lines. -/
theorem inverse_diagonal {a b : G} (p : a*b=b*a) (q : P.activeCosets a)
    {y : G} (e : QuotientGroup.mk y = q.val) :
    let r : P.transferFiber a ≃ₗ[k] P.transferFiber a :=
      centralTransport (P.centerObject h n) b p
    (r.symm (P.cosetVector h n q)).val q.val.out = (P.cosetWeight a b y)⁻¹ := by
  intro r
  let v := P.cosetVector h n q
  let w := r.symm v
  have nz : v.val y ≠ 0 := (P.cosetVector_ne_zero_iff h n q y).mpr e
  have eval : w.val y = v.val y * w.val q.val.out := by
    rw [P.eval_of_coset w e, P.eval_of_coset v e,
      show v.val q.val.out = 1 from P.cosetVector_out h n q, mul_one]
  have eq : P.translate h b p w = v :=
    (P.centerObject_transport h n b p w).symm.trans (r.apply_symm_apply v)
  have atFrame (z : G) : (doubleTheta ω a b z : kˣ).val * w.val (b*z) = v.val z :=
    congrArg (fun f : P.transferFiber a => f.val z) eq
  change w.val q.val.out = _
  unfold cosetWeight
  split
  · rename_i hb
    have hy := atFrame y
    rw [ConjugationAction.target_eq b y, w.property.2 _ _ hb, eval] at hy
    apply eq_inv_of_mul_eq_one_right
    apply mul_left_cancel₀ nz
    rw [mul_one]
    exact Eq.trans (by ac_rfl) hy
  · rename_i hb
    have zero : v.val (b⁻¹*y) = 0 := by
      by_contra ne
      have same := (P.cosetVector_ne_zero_iff h n q (b⁻¹*y)).mp ne
      have mem := QuotientGroup.eq.mp (same.trans e.symm)
      exact hb (by simpa [rightConjugation, mul_assoc] using mem)
    have z := atFrame (b⁻¹*y)
    rw [mul_inv_cancel_left, zero, eval] at z
    rw [inv_zero]
    exact (mul_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (Units.ne_zero _))).resolve_left nz

/-- The left-action character `χ_A(a,b)` of equation (II.18) for a transversal `s`. -/
def leftSectionCharacterWith (s : G ⧸ P.H → G) (a b : G) : k :=
  if a*b=b*a then ∑ q : P.activeCosets a, P.leftCosetWeight a b (s q.val) else 0

/-- The left-action character of `A(H,F,γ,ε)` is the trace of inverse transport. -/
theorem inverseFluxCharacter_algebra_with (s : G ⧸ P.H → G)
    (hs : ∀ q, QuotientGroup.mk (s q) = q) (a b : G) :
    inverseFluxCharacter (P.algebra h n).X a b = P.leftSectionCharacterWith s a b := by
  unfold inverseFluxCharacter leftSectionCharacterWith
  split
  · rename_i p
    let r : P.transferFiber a ≃ₗ[k] P.transferFiber a :=
      centralTransport (P.centerObject h n) b p
    change LinearMap.trace k (P.transferFiber a) r.symm.toLinearMap = _
    rw [← LinearMap.trace_conj' r.symm.toLinearMap (P.coordinates h n a), trace_pi_single]
    refine Finset.sum_congr rfl fun q _ => ?_
    have ha : P.active a (s q.val) := by
      have m := P.out_mem (s q.val)
      rw [hs] at m
      simpa only [mul_inv_cancel_left] using (P.active_mul_iff a q.val.out m).mpr q.property
    rw [P.leftCosetWeight_eq_inv h n p ha]
    exact P.inverse_diagonal h n p q (hs q.val)
  · rfl

end TwistedEtaleDatum
end CatLib
