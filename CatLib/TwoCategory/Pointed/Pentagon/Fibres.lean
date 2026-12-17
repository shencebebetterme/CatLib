/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:52:01 +08:00
-/
module

public import CatLib.TwoCategory.Pointed.Pentagon.Change
public import CatLib.TwoCategory.Pointed.Pentagon.Inclusion

/-! # The choices of a monoidal lift

After choosing a single lift, the other lifts of the same degree
homomorphism, modulo unital modifications of their tensorators, are
classified by third cohomology. This also classifies choices of a
coherent subgroup inclusion with the subgroup held fixed.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Pointed.Pentagon
open CategoryTheory
open scoped Bicategory CategoryTheory.Prod Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false

universe u v w
variable {G : Type u} {H : Type w} {A : Type v} [Group G] [Group H] [CommGroup A]

/-- The ordinary associator pentagon means precisely that the four-coboundary
is identically one. -/
theorem associator_iff (j : G → G → G → A) :
    IsAssociatorCocycle j ↔ ∀ a b c d, fourCoboundary j a b c d = 1 := by
  unfold IsAssociatorCocycle
  refine forall_congr' fun a => forall_congr' fun b => forall_congr' fun c =>
    forall_congr' fun d => ?_
  rw [fourCoboundary, div_eq_one, eq_comm]
  exact iff_of_eq (congrArg (· = j (a*b) c d * j a b (c*d))
    (show j a b c * j a (b*c) d * j b c d = j b c d * j a (b*c) d * j a b c by ac_rfl))

namespace Gauge

variable {M : Model G A} {N : Model H A} {f : G →* H} (F B : Gauge M N f)

/-- The ratio of two comparison modifications, in scalar coordinates. -/
def ratio (a b c : G) := F.iso.scalar a b c / B.iso.scalar a b c

/-- Both pentagons have the same defect, so the ratio is a three-cocycle. -/
theorem ratio_cocycle : IsAssociatorCocycle (F.ratio B) := by
  apply (associator_iff _).mpr
  intro a b c d
  have he := mul_left_cancel ((F.boundary a b c d).symm.trans (B.boundary a b c d))
  have h : fourCoboundary (F.ratio B) a b c d =
      fourCoboundary F.iso.scalar a b c d / fourCoboundary B.iso.scalar a b c d := by
    simp only [ratio, fourCoboundary, div_mul_div_comm]
    rw [div_div_div_comm]
  rw [h, he]
  simp

/-- Multiply a lift by the normalized three-cocycle `j` without changing
the underlying degree map or either pentagonator. -/
def act {j : G → G → G → A} (h : IsAssociatorCocycle j) (n : IsNormalizedAssociator j) :
    Gauge M N f := by
  refine ofCochain (j := fun a b c => F.iso.scalar a b c * j a b c) ?_ ?_
  · constructor <;> intros <;> simp [F.normalized.left,F.normalized.middle,F.normalized.right,
      n.left,n.middle,n.right]
  · intro a b c d
    rw [fourCoboundary_mul, (associator_iff _).mp h, mul_one, F.boundary]

@[simp] theorem act_ratio {j : G → G → G → A} (h : IsAssociatorCocycle j)
    (n : IsNormalizedAssociator j) : (F.act h n).ratio F = j := by
  funext a b c
  exact mul_div_cancel_left _ _

end Gauge

section Classification
variable {G A : Type u} [Group G] [CommGroup A]
  {M : Model G A} {N : Model H A} {f : G →* H}

/-- Equality of relative third cohomology classes is equivalent to existence
of a compatible modification of the tensorator. -/
theorem change_iff_class (B F K : Gauge M N f) : Nonempty (Change F K) ↔
    (F.ratio_cocycle B).cohomologyClass = (K.ratio_cocycle B).cohomologyClass := by
  rw [change_iff, IsAssociatorCocycle.cohomologyClass_eq_iff]
  apply exists_congr
  intro t
  simp only [IsAssociatorGauge, Gauge.ratio, div_mul_eq_mul_div, div_left_inj]

/-- Tensorator modifications give an equivalence relation on monoidal lifts. -/
def changeSetoid (M : Model G A) (N : Model H A) (f : G →* H) : Setoid (Gauge M N f) where
  r F K := Nonempty (Change F K)
  iseqv := {
    refl := fun F => (change_iff_class F F F).mpr rfl
    symm := fun {F K} p => (change_iff_class F K F).mpr ((change_iff_class F F K).mp p).symm
    trans := fun {F K L} p q => (change_iff_class F F L).mpr
      (((change_iff_class F F K).mp p).trans ((change_iff_class F K L).mp q)) }

/-- Given a base lift, the entire fibre of monoidal lifts modulo
modification is in bijection with `H³(G,A)`. -/
def liftClasses (B : Gauge M N f) : Quotient (changeSetoid M N f) ≃
    groupCohomology (trivialAssociatorCoefficients G A) 3 := by
  let q := Quotient.lift (s := changeSetoid M N f)
    (fun F => (F.ratio_cocycle B).cohomologyClass) (fun F K p => (change_iff_class B F K).mp p)
  apply Equiv.ofBijective q
  constructor
  · intro X Y
    induction X using Quotient.inductionOn with | _ X =>
      induction Y using Quotient.inductionOn with | _ Y =>
        intro h
        exact Quotient.sound ((change_iff_class B X Y).mpr h)
  · intro ξ
    obtain ⟨_, h, rfl⟩ := exists_associatorCocycle_of_class ξ
    obtain ⟨j, hj, n, e⟩ := h.exists_normalized
    refine ⟨Quotient.mk _ (B.act hj n), ?_⟩
    change ((B.act hj n).ratio_cocycle B).cohomologyClass = _
    refine Eq.trans ?_ ((h.cohomologyClass_eq_iff hj).mpr e).symm
    rw [IsAssociatorCocycle.cohomologyClass_eq_iff, B.act_ratio]
    exact ⟨fun _ _ => 1, fun _ _ _ => by simp [associatorCoboundary]⟩

/-- Specialization to the coherent subgroup multiplication choices,
with one given normalized trivialization as base point. -/
def subgroupClasses (M : Model G A) (S : Subgroup G) (t : Trivialization M.scalar S) :
    Quotient (changeSetoid (Model.trivial S A) M S.subtype) ≃
      groupCohomology (trivialAssociatorCoefficients S A) 3 :=
  liftClasses t.inclusion

end Classification
end CatLib.TwoCategory.Pointed.Pentagon
