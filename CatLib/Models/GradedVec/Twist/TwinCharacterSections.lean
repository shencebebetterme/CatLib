/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 17:11:57 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.TwinCharacterTrace
public import CatLib.Models.GradedVec.Twist.EtaleDimension
public import CatLib.Models.GradedVec.Twist.EtaleAlgebra

/-! # The character of a transferred twisted subgroup algebra

See *Twin Algebras: Condensable Algebras beyond Anyons*, arXiv:2605.31602v2,
Proposition II.7, equation (II.18). In the right-transport convention of CatLib,
the fixed coset `yH` contributes `θ_a(b,y) R(t,d) / θ_a(y,t)`, where
`t = y⁻¹by ∈ H` and `d = y⁻¹ay ∈ F`. The coefficient is independent of
the choice of representative `y`.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedEtaleDatum
open CategoryTheory GradedVec TwistedGradedVec
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe u
variable {G k : Type u} [Group G] [Field k] {ω : G → G → G → kˣ}
    (P : TwistedEtaleDatum ω) (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)

/-- The coordinate vector `δ_q` supported on the active coset `q = yH`. -/
def cosetVector {a : G} (q : P.activeCosets a) : P.transferFiber a :=
  (P.coordinates h n a).symm (Pi.single q 1)

theorem cosetVector_out {a : G} (q : P.activeCosets a) :
    (P.cosetVector h n q).val q.val.out = 1 := by
  change P.coordinates h n a (P.cosetVector h n q) q = 1
  rw [cosetVector, LinearEquiv.apply_symm_apply, Pi.single_eq_same]

/-- Transport of a section within one coset scales its value by the transition factor. -/
theorem eval_of_coset {a : G} (f : P.transferFiber a) {q : G ⧸ P.H} {y : G}
    (e : QuotientGroup.mk y = q) :
    f.val y = (P.transition a q.out (q.out⁻¹*y) : k) * f.val q.out := by
  subst q
  simpa only [mul_inv_cancel_left] using
    f.property.2 (QuotientGroup.mk y : G ⧸ P.H).out _ (P.out_mem y)

theorem cosetVector_ne_zero_iff {a : G} (q : P.activeCosets a) (y : G) :
    (P.cosetVector h n q).val y ≠ 0 ↔ QuotientGroup.mk y = q.val := by
  constructor
  · intro nz
    let r : G ⧸ P.H := QuotientGroup.mk y
    by_contra ne
    rw [P.eval_of_coset _ (rfl : QuotientGroup.mk y = r)] at nz
    by_cases hr : P.active a r.out
    · have neq : (⟨r,hr⟩ : P.activeCosets a) ≠ q := fun e => ne (congrArg Subtype.val e)
      have zero : (P.cosetVector h n q).val r.out = 0 := by
        change P.coordinates h n a (P.cosetVector h n q) ⟨r,hr⟩ = 0
        rw [cosetVector, LinearEquiv.apply_symm_apply, Pi.single_eq_of_ne neq]
      exact nz (by rw [zero, mul_zero])
    · exact nz (by rw [(P.cosetVector h n q).property.1 _ hr, mul_zero])
  · intro e
    rw [P.eval_of_coset _ e, P.cosetVector_out, mul_one]
    exact Units.ne_zero _

/-- The coefficient of a fixed coset in degree `a`, extended by zero if
`b yH ≠ yH`. The transition is `R(y⁻¹by,y⁻¹ay) / θ_a(y,y⁻¹by)`. -/
def cosetWeight (a b y : G) : k :=
  if rightConjugation y b ∈ P.H then
    (doubleTheta ω a b y : kˣ).val * (P.transition a y (rightConjugation y b) : k)
  else 0

/-- On a fixed active coset the coefficient is
`θ_a(b,y) R(y⁻¹by,y⁻¹ay) / θ_a(y,y⁻¹by)`. -/
theorem cosetWeight_of_mem {a b y : G} (ha : rightConjugation y a ∈ P.F)
    (hb : rightConjugation y b ∈ P.H) :
    P.cosetWeight a b y = (doubleTheta ω a b y : kˣ).val *
      (P.R ⟨_,hb⟩ ⟨_,ha⟩ : k) / (doubleTheta ω a y (rightConjugation y b) : kˣ).val := by
  rw [cosetWeight, ite_eq_left hb, transition, P.transportCoeff_of_mem hb ha,
    Units.val_div_eq_div_val, mul_div_assoc]

/-- For `ab = ba`, the coefficient of `δ_q` in `r_b δ_q` can be computed in
any frame `y` of `q`. Off the fixed locus it is zero. -/
theorem translate_diagonal {a b : G} (p : a*b=b*a) (q : P.activeCosets a)
    {y : G} (e : QuotientGroup.mk y = q.val) :
    (P.translate h b p (P.cosetVector h n q)).val q.val.out = P.cosetWeight a b y := by
  let v := P.cosetVector h n q
  have nz : v.val y ≠ 0 := (P.cosetVector_ne_zero_iff h n q y).mpr e
  have eq : v.val y * (P.translate h b p v).val q.val.out = (P.translate h b p v).val y := by
    rw [P.eval_of_coset v e, P.eval_of_coset (P.translate h b p v) e,
      show v.val q.val.out = 1 from P.cosetVector_out h n q, mul_one]
  apply mul_left_cancel₀ nz
  rw [eq]
  change (doubleTheta ω a b y : kˣ).val * v.val (b*y) = v.val y * P.cosetWeight a b y
  unfold cosetWeight
  split
  · rename_i hb
    rw [ConjugationAction.target_eq b y, v.property.2 _ _ hb]
    ac_rfl
  · rename_i hb
    have z : v.val (b*y) = 0 := by
      by_contra ne
      have same := (P.cosetVector_ne_zero_iff h n q (b*y)).mp ne
      have mem := QuotientGroup.eq.mp (e.trans same.symm)
      exact hb (by simpa [rightConjugation, mul_assoc] using mem)
    rw [z, mul_zero, mul_zero]

variable [Fintype G]

/-- The commuting-pair character with representatives `s : G/H → G`.
Only the cosets satisfying `y⁻¹ay ∈ F` and `y⁻¹by ∈ H` contribute. -/
def sectionCharacterWith (s : G ⧸ P.H → G) (a b : G) : k :=
  if a*b=b*a then ∑ q : P.activeCosets a, P.cosetWeight a b (s q.val) else 0

/-- The coset sum using the standard representatives of `G/H`. -/
def sectionCharacter : G → G → k := P.sectionCharacterWith Quotient.out

/-- Equation (II.18). Evaluation of the actual half-braiding agrees with the
fixed-coset sum for every section of `G → G/H`. -/
theorem fluxCharacter_algebra_with (s : G ⧸ P.H → G)
    (hs : ∀ q, QuotientGroup.mk (s q) = q) (a b : G) :
    fluxCharacter (P.algebra h n).X a b = P.sectionCharacterWith s a b := by
  unfold fluxCharacter sectionCharacterWith
  split
  · rename_i p
    have eq : (centralTransport (P.centerObject h n) b p).toLinearMap = P.translate h b p :=
      LinearMap.ext (P.centerObject_transport h n b p)
    change LinearMap.trace k _ (centralTransport (P.centerObject h n) b p).toLinearMap = _
    rw [eq]
    change LinearMap.trace k (P.transferFiber a) (P.translate h b p) = _
    rw [← LinearMap.trace_conj' (P.translate h b p) (P.coordinates h n a), trace_pi_single]
    exact Finset.sum_congr rfl fun q _ => P.translate_diagonal h n p q (hs q.val)
  · rfl

/-- The character of `A(H,F,γ,ε)` is its explicit fixed-coset sum. -/
theorem fluxCharacter_algebra (a b : G) :
    fluxCharacter (P.algebra h n).X a b = P.sectionCharacter a b :=
  P.fluxCharacter_algebra_with h n _ (fun q => QuotientGroup.out_eq' q) a b

end CatLib.TwistedEtaleDatum
