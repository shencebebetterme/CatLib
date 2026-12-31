/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 10:52:05 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AnalyticCovers

/-! # Monodromy on the points of a regular lift -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open MulOpposite
open scoped unitInterval

variable {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y] [Group G]
    {q : Y → X} [MulAction G Y]

namespace Transport

variable (h : IsQuotientCoveringMap q G) {x : X} (y : q ⁻¹' {x})

def loops : (FundamentalGroup X x)ᵐᵒᵖ →* G where
  toFun a := (h.fundamentalGroupToMulOpposite y a.unop).unop
  map_one' := by simp
  map_mul' a b := by simp

theorem onto [PathConnectedSpace Y] : Surjective (loops h y) := by
  intro g
  obtain ⟨a,e⟩ := h.fundamentalGroupToMulOpposite_surjective y (op g)
  exact ⟨op a,congrArg unop e⟩

theorem compute (p : Path x x) (l : C(I,Y)) (e : q ∘ l = p) (z : l 0 = y.val) :
    loops h y (op (FundamentalGroup.fromPath (.mk p))) • y.val = l 1 :=
  h.unop_fundamentalGroupToMulOpposite_smul.trans (h.isCoveringMap.monodromy_eq_apply_one e z)

theorem follow (p : Path x x) :
    ∃ l : C(I,Y), q ∘ l = p ∧ l 0 = y.val ∧
      l 1 = loops h y (op (FundamentalGroup.fromPath (.mk p))) • y.val := by
  have a : p.toContinuousMap 0 = q y.val := p.source.trans (show q y.val = x from y.2).symm
  have e := h.isCoveringMap.liftPath_lifts p.toContinuousMap y.val a
  have z := h.isCoveringMap.liftPath_zero p.toContinuousMap y.val a
  exact ⟨_,e,z,(compute h y p _ e z).symm⟩

end Transport

namespace Point

variable {B S : Type} [CommRing B] [CommRing S] [Algebra B S] [Algebra B ℂ]
    {H : Subgroup (RingAut S)} {f : Point B S → X}

/-- Record the endpoint using the action on the coordinate ring. -/
def Monodromy (f : Point B S → X) {x : X} (y : Point B S)
    (act : (FundamentalGroup X x)ᵐᵒᵖ →* H) : Prop :=
  Surjective act ∧ f y = x ∧ ∀ p : Path x x,
    ∃ l : C(I,Point B S), f ∘ l = p ∧ l 0 = y ∧
      ∀ a, (l 1).hom ((act (op (FundamentalGroup.fromPath (.mk p)))).val a) = y.hom a

theorem Preserves.monodromy [PathConnectedSpace (Point B S)] (h : Preserves B H)
    (cov : let _ := h.action
           IsQuotientCoveringMap f H)
    {x : X} (y : Point B S) (e : f y = x) :
    ∃ act : (FundamentalGroup X x)ᵐᵒᵖ →* H, Monodromy f y act := by
  let _ := h.action
  let z : f ⁻¹' {x} := ⟨y,e⟩
  let act := Transport.loops cov z
  refine ⟨act,Transport.onto cov z,e,fun p => ?_⟩
  obtain ⟨l,w,r,s⟩ := Transport.follow cov z p
  refine ⟨l,w,r,fun a => ?_⟩
  let g := act (op (FundamentalGroup.fromPath (.mk p)))
  rw [show l 1 = g • y from s]
  change y.hom (g.val.symm (g.val a)) = y.hom a
  rw [RingEquiv.symm_apply_apply]

end Point

end CatLib.Frobenius.External.Companion.Specialization
