/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Counting
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Symmetry
public import CatLib.FusionCategory.Finiteness.ModuleRestriction

/-! # Endpoint exchange on module categories

An autoequivalence exchanging the two endpoint generators always
interchanges the two rank-eight and the two rank-sixteen fibers. This
does not require the autoequivalence to be strictly involutive.
-/

@[expose] public section
noncomputable section

namespace CatLib.MoritaClassification.HeckeRules
open CategoryTheory MonoidalCategory MonoidalLeftAction Actions SemisimpleModuleModel
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
universe u

variable {C : Type u} [Category.{0} C] [FusionCategory ℂ C]
    (H : HeckeRules C) (F : C ⥤ C) [F.Monoidal] [F.IsEquivalence] [F.Linear ℂ] [F.Additive]

omit [F.Monoidal] [F.IsEquivalence] [F.Linear ℂ] [F.Additive] in
/-- It suffices to check the three generators. -/
def Reverses : Prop :=
  ∀ c, Nonempty (F.obj (H.e (generator c)).rep ≅ (H.e (generator (rev c))).rep)

private theorem exchange (r : Model) (c : Color) (i j : Fin r.rank) :
    r.triple.N (rev c) i j = r.triple.exchange.N c i j := by fin_cases c <;> rfl

variable (swap : H.Reverses F)
include swap

theorem lifts_restrict {M : SemisimpleModuleModel.{u} ℂ C} {r : Model} (h : H.Lifts M r) :
    H.Lifts (M.restrict F) r.flip := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨p,hp⟩ := r.exchange_iso
  refine ⟨p.symm.trans f, fun c i j => ?_⟩
  obtain ⟨s⟩ := swap c
  have h' : moduleActionMatrix ℂ (F.obj (H.e (generator c)).rep) (f (p.symm i)) (f (p.symm j)) =
      moduleActionMatrix ℂ (H.e (generator (rev c))).rep (f (p.symm i)) (f (p.symm j)) :=
    congrArg Nat.cast (Linear.homCongr ℂ (Iso.refl (f (p.symm i)).rep)
      ((actionRight C (f (p.symm j)).rep).mapIso s)).finrank_eq
  exact h'.trans ((hf _ _ _).trans (by rw [exchange, hp, p.apply_symm_apply, p.apply_symm_apply]))

theorem actionRow_restrict (x : ModuleClass C) :
    H.actionRow (restrictPerm ℂ F x) = (H.actionRow x).flip := by
  induction x using Quotient.inductionOn with
  | _ M =>
    exact (H.actionRow_iff (M.restrict F) _).mpr
      (H.lifts_restrict F swap ((H.actionRow_iff M _).mp rfl))

/-- Twisting is a bijection of the two fibers. -/
def exchangeFiber (r : Model) : H.Fiber r ≃ H.Fiber r.flip :=
  (restrictPerm ℂ F).subtypeEquiv (by
    intro x
    rw [H.actionRow_restrict F swap]
    exact (Function.LeftInverse.injective (f := Model.flip) (g := Model.flip)
      (by intro t; cases t <;> rfl)).eq_iff.symm)

/-- An endpoint exchange cannot fix any rank-eight or rank-sixteen lift. -/
theorem restrict_ne (x : ModuleClass C)
    (rank : moduleClassRank x = 8 ∨ moduleClassRank x = 16) : restrictPerm ℂ F x ≠ x := by
  intro eq
  have h := H.actionRow_restrict F swap x
  rw [eq] at h
  rw [← H.actionRow_rank] at rank
  revert rank h
  generalize H.actionRow x = r
  cases r <;> decide

theorem card_flip (r : Model) : Nat.card (H.Fiber r) = Nat.card (H.Fiber r.flip) :=
  Nat.card_congr (H.exchangeFiber F swap r)

theorem algebra_flip (r : Model) :
    GoldenRatio.HasAlgebra H.e r.profile ↔ GoldenRatio.HasAlgebra H.e r.flip.profile :=
  (H.fiber_algebra_iff r).symm.trans
    ((H.exchangeFiber F swap r).nonempty_congr.trans (H.fiber_algebra_iff r.flip))

end CatLib.MoritaClassification.HeckeRules
