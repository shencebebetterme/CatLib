/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Classification
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.Recognition

/-! # The endpoint exchange in Table 1

Restriction along a diagram reflection acts on the module quotient.
On a row of size two its value at either class is the other class.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification
open CategoryTheory SemisimpleModuleModel Actions
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {C : Type} [Category.{0} C] [FusionCategory ℂ C]

/-- The action of a diagram reflection on every row, including the
effect on the dual tensor classes. -/
def ExchangesRows (F : C ⥤ C) [F.Monoidal] [F.IsEquivalence] [F.Linear ℂ] [F.Additive] : Prop :=
  ∀ (r : Row) (x : RankFiber C r.moduleRank),
    dualClass ℂ C (restrictPerm ℂ F x.val) = dualClass ℂ C x.val ∧
    (restrictPerm ℂ F x.val = x.val ↔ r.count = 1) ∧
    ∀ y : RankFiber C r.moduleRank, y ≠ x → restrictPerm ℂ F x.val = y.val

def EndpointExchange (H : HeckeRules C) : Prop :=
  ∃ (F : C ⥤ C) (_ : F.Monoidal) (_ : F.IsEquivalence) (_ : F.Linear ℂ) (_ : F.Additive),
    H.Reverses F ∧ ExchangesRows F

namespace HeckeCenter
variable (H : HeckeRules C) (h : HeckeCenter C)
    {M : SemisimpleModuleModel.{0} ℂ C} (hm : H.Lifts M .r2)
    (F : C ⥤ C) [F.Monoidal] [F.IsEquivalence] [F.Linear ℂ] [F.Additive] (swap : H.Reverses F)

include h hm swap in
private theorem moves (r : Row) (two : r.count = 2)
    (x : ModuleClass C) (rank : moduleClassRank x = r.moduleRank) :
    restrictPerm ℂ F x ≠ x := by
  have small : r.moduleRank = 2 ∨ r.moduleRank = 4 ∨
      r.moduleRank = 8 ∨ r.moduleRank = 16 := by
    revert two
    cases r <;> decide
  rcases small with a | a | a
  · induction x using Quotient.inductionOn with
    | _ N =>
      have e := (H.actionRow_rank (moduleClass N)).trans (rank.trans a)
      apply Ne.symm
      apply h.restrict_ne_joint H F swap (M := N)
      apply (H.actionRow_iff N _).mp
      revert e
      cases H.actionRow (moduleClass N) <;> decide
  · induction x using Quotient.inductionOn with
    | _ N =>
      have e := (H.actionRow_rank (moduleClass N)).trans (rank.trans a)
      apply Ne.symm
      apply h.exchange_four_ne H F swap hm (h.restrict_ne_joint H F swap hm) (N := N)
      apply (H.actionRow_iff N _).mp
      revert e
      cases H.actionRow (moduleClass N) <;> decide
  · exact H.restrict_ne F swap x (by rw [rank]; exact a)

include h hm swap in
theorem exchangesRows (c : Classification C) : ExchangesRows F := by
  intro r x
  have d := dualClass_restrict ℂ C F x.val
  let z : RankFiber C r.moduleRank :=
    ⟨restrictPerm ℂ F x.val, ((c.duals _ _).mp d).trans x.property⟩
  refine ⟨d,?_⟩
  have sizes : r.count = 1 ∨ r.count = 2 := by cases r <;> decide
  rcases sizes with one | two
  · have sub := (Nat.card_eq_one_iff_unique.mp ((c.counts r).trans one)).1
    exact ⟨iff_of_true (congrArg Subtype.val (sub.elim z x)) one,
      fun y _ => congrArg Subtype.val (sub.elim z y)⟩
  · have moved := h.moves H hm F swap r two x.val x.property
    have other := (Nat.card_eq_two_iff' x).mp ((c.counts r).trans two)
    have nz : z ≠ x := fun e => moved (congrArg Subtype.val e)
    exact ⟨iff_of_false moved (by omega),fun _ ny => congrArg Subtype.val (other.unique nz ny)⟩

include h hm in
theorem table_exchange (c : Classification C) : EndpointExchange H := by
  obtain ⟨F,⟨m⟩,a,l,e,s⟩ := H.reversing_of_positive h.pseudoUnitary
  exact ⟨F,m,e,l,a,s,h.exchangesRows H hm F s c⟩

end HeckeCenter
end CatLib.MoritaClassification
