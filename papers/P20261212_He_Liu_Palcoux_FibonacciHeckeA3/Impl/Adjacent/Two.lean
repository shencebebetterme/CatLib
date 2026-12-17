/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.TwoBase
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Restriction.Rules

/-! # At most two rank-two lifts

All mixed functor categories have the hypotheses of the numerical
rank-two theorem over the actual reverse dual. In the nonregular case
they have simple functors of dimension 1 + φ. In either case one can
reflect the resulting equivalences through postcomposition.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open DualModuleCategory Actions HeckeRules FusionCenter
open scoped goldenRatio MonoidalLeftAction Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
attribute [local instance] mixedAbelian mixedFinite mixedFusion mixedLinear centerRigid fusionCategory_center

universe u
variable {C : Type u} [Category.{0} C] [FusionCategory ℂ C]
    (H : HeckeRules C) (h : HeckeCenter C) {M N T : SemisimpleModuleModel.{u} ℂ C}

/-- Any triple of pairwise inequivalent lifts would give three distinct
elements in the fiber. -/
theorem HeckeRules.fiber_card_le_two (r : Model)
    (bound : ∀ M N T : SemisimpleModuleModel.{u} ℂ C, H.Lifts M r → H.Lifts N r →
      H.Lifts T r → moduleClass M = moduleClass N ∨ moduleClass M = moduleClass T ∨
        moduleClass N = moduleClass T) : Nat.card (H.Fiber r) ≤ 2 := by
  have tri (x y z : H.Fiber r) : x = y ∨ x = z ∨ y = z := by
    obtain ⟨x,hx⟩ := x
    obtain ⟨y,hy⟩ := y
    obtain ⟨z,hz⟩ := z
    suffices x = y ∨ x = z ∨ y = z from this.imp Subtype.ext (Or.imp Subtype.ext Subtype.ext)
    induction x using Quotient.inductionOn with
    | _ M =>
      induction y using Quotient.inductionOn with
      | _ N =>
        induction z using Quotient.inductionOn with
        | _ T =>
          exact bound M N T ((H.actionRow_iff _ _).mp hx) ((H.actionRow_iff _ _).mp hy)
            ((H.actionRow_iff _ _).mp hz)
  cases isEmpty_or_nonempty (H.Fiber r) with
  | inl empty => simp
  | inr nz =>
    let a := Classical.choice nz
    let f : H.Fiber r → Bool := fun x => decide (a = x)
    have inj : Function.Injective f := by
      intro x y hxy
      rcases tri a x y with hx | hy | eq
      · subst x
        simpa [f] using hxy
      · subst y
        simpa [f, eq_comm] using hxy
      · exact eq
    simpa using Nat.card_le_card_of_injective f inj

namespace HeckeCenter

local notation "K" => RightExactModuleFunctor C M.carrier N.carrier ℂ
local notation "D" => (DualModuleCategory C M.carrier ℂ)ᴹᵒᵖ
local instance mixedDualRigid : RigidCategory D := (mixedFusion M).rigid
include h

/-- The exceptional table and duality on the reverse dual at a rank-two lift. -/
theorem mixed_exceptional (hm : H.Lifts M .r2) :
    ∃ e : Fin 7 ≃ SimpleClass D, MixedTwo.Rules e ∧ categoryTable ℂ e = Exceptional.based ∧
      ∀ i, fusionDualClass ℂ (e i) = e (Exceptional.dual i) := by
  let := finite_model M
  let := SimpleClass.fintype ℂ M.carrier
  let t := mixedComparison M
  let c := h.along t (exactAction M)
  have eq : c.m = candidate 2 1 := by
    apply c.fixed.heckeRank_two_iff.mp
    rw [show heckeRank c.m = _ from h.along_rank H t (exactAction M), Nat.card_eq_fintype_card, hm.card]
    rfl
  obtain ⟨e, R, tb, dual, _⟩ := c.exceptional_rules eq
  exact ⟨e,R,tb,dual⟩

/-- Between inequivalent rank-two modules there is a simple functor
acting on dimensions by 1 + φ. -/
theorem mixed_minimum (hm : H.Lifts M .r2) (hn : H.Lifts N .r2)
    (ne : moduleClass M ≠ moduleClass N) :
    ∃ i : SimpleClass K, ∀ m, mixedWeight N (i.rep.obj.toFunctor.obj m) =
      (1 + φ) * mixedWeight M m := by
  obtain ⟨e,R,tb,_⟩ := h.mixed_exceptional H hm
  let := SimpleClass.fintype ℂ K
  obtain ⟨B, eval⟩ := h.mixed_data H hm hn e tb
  rcases B.regular_or_odd R with E | ⟨i, _, _, p, _⟩
  · have t := reflect_mixed M M N ((moritaRegularTarget ℂ C M.carrier).trans E.some.inverse)
    exact False.elim (ne (moduleClass_eq.mpr ⟨t⟩))
  · refine ⟨i, fun m => ?_⟩
    simpa [B.value i, p] using eval i.rep m

/-- The upper bound in Theorem 7.1 for a marked Hecke category with
the specified center data. No exceptional ring or enumeration is assumed. -/
theorem two_bound : Nat.card (H.Fiber .r2) ≤ 2 := by
  apply H.fiber_card_le_two
  intro M N T hm hn ht
  obtain ⟨e,R,tb,_⟩ := h.mixed_exceptional H hm
  let := SimpleClass.fintype ℂ (RightExactModuleFunctor C M.carrier M.carrier ℂ)
  let := SimpleClass.fintype ℂ (RightExactModuleFunctor C M.carrier N.carrier ℂ)
  let := SimpleClass.fintype ℂ (RightExactModuleFunctor C M.carrier T.carrier ℂ)
  obtain ⟨A, _⟩ := h.mixed_data H hm hm e tb
  obtain ⟨B, _⟩ := h.mixed_data H hm hn e tb
  obtain ⟨L, _⟩ := h.mixed_data H hm ht e tb
  rcases A.at_most_two R B L with F | G | E
  · exact .inl (moduleClass_eq.mpr ⟨reflect_mixed M M N F.some⟩)
  · exact .inr (.inl (moduleClass_eq.mpr ⟨reflect_mixed M M T G.some⟩))
  · exact .inr (.inr (moduleClass_eq.mpr ⟨reflect_mixed M N T E.some⟩))

end HeckeCenter
end CatLib.MoritaClassification
