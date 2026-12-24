/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 23:35:00 +08:00
-/
module

public import CatLib.FusionRing.Analysis.FusionSubspace
public import CatLib.FusionRing.Analysis.ProjectionTransport

/-! # The smallest coordinate ideal containing a fusion subalgebra

In the standard normalization this gives a surjection from the
subalgebras of Definition 6.1 onto the nonzero biprojections. Taking a
subalgebra to the ideal of its unit is a closure operation.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra
open FunctionBlocks Finset
open scoped Classical ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    {P : FusionBialgebra I A} {S : Submodule ℂ (I → ℂ)}

/-- Points at which some element of the subspace is nonzero. -/
def active (S : Submodule ℂ (I → ℂ)) : Set I := {i | eval S i ≠ 0}

omit [Fintype I] in
theorem mem_active {i : I} : i ∈ active S ↔ ∃ x ∈ S, x i ≠ 0 := by
  change eval S i ≠ 0 ↔ _
  rw [Function.ne_iff]
  exact ⟨fun ⟨x,n⟩ => ⟨_,x.property,n⟩,fun ⟨x,h,n⟩ => ⟨⟨x,h⟩,n⟩⟩

omit [Fintype I] in
theorem active_mono {T : Submodule ℂ (I → ℂ)} (h : S ≤ T) : active S ⊆ active T := by
  intro i a
  obtain ⟨x,hx,n⟩ := mem_active.mp a
  exact mem_active.mpr ⟨x,h hx,n⟩

def coordinateIdeal (s : Set I) := LinearMap.range (extend s)

omit [Fintype I] in
theorem mem_coordinateIdeal {s : Set I} {x : I → ℂ} :
    x ∈ coordinateIdeal s ↔ Function.support x ⊆ s :=
  ⟨fun ⟨_,e⟩ => e ▸ extend_support _,fun a => ⟨_,extend_range a⟩⟩

omit [Fintype I] in
theorem coordinateIdeal_adjunction {s : Set I} :
    S ≤ coordinateIdeal s ↔ active S ⊆ s := by
  constructor
  · intro h i a
    obtain ⟨x,hx,n⟩ := mem_active.mp a
    exact mem_coordinateIdeal.mp (h hx) n
  intro h x hx
  exact mem_coordinateIdeal.mpr (fun i n => h (mem_active.mpr ⟨_,hx,n⟩))

omit [Fintype I] in
theorem active_coordinateIdeal (s : Set I) : active (coordinateIdeal s) = s := by
  refine Set.Subset.antisymm (coordinateIdeal_adjunction.mp le_rfl) ?_
  intro i a
  exact mem_active.mpr ⟨indicator s,mem_coordinateIdeal.mpr (support_indicator s).le,
    indicator_ne_zero.mpr a⟩

theorem coordinate_iff_points :
    S = coordinateIdeal (active S) ↔ ∀ i ∈ active S, point i ∈ S := by
  constructor
  · intro h i a
    rw [h,mem_coordinateIdeal,support_point]
    exact Set.singleton_subset_iff.mpr a
  intro h
  refine le_antisymm (coordinateIdeal_adjunction.mpr (Set.Subset.refl _)) ?_
  intro x hx
  rw [expand_points x]
  refine S.sum_mem fun i _ => ?_
  by_cases p : x i = 0
  · rw [p,zero_smul]; exact S.zero_mem
  exact S.smul_mem _ (h _ (mem_coordinateIdeal.mp hx p))

omit [Fintype I] in
theorem indicator_fixed {x : I → ℂ} (a : x ∈ S) :
    indicator (active S) * x = x :=
  extend_range_iff.mp (coordinateIdeal_adjunction.mpr (Set.Subset.refl (active S)) a)

namespace IsFusionSubalgebra
variable (h : P.IsFusionSubalgebra S)
include h

theorem lift_one : decode h.mul 1 = indicator (active S) := by
  ext1 i
  by_cases u : eval S i = 0
  · rw [decode_zero h.mul _ u]
    simp [indicator,active,u]
  rw [decode_eval h.mul _ u,Pi.one_apply,indicator_eq_one.mpr u]

theorem indicator_mem : indicator (active S) ∈ S :=
  h.lift_one ▸ decode_mem h.mul 1

theorem closed_active : P.FusionSupport (active S) where
  unit := mem_active.mpr ⟨_,h.unit,by rw [point_self]; exact one_ne_zero⟩
  dual := by
    intro i a
    obtain ⟨x,hx,n⟩ := mem_active.mp a
    exact mem_active.mpr ⟨_,h.adjoint hx,by
      rw [P.adjoint_apply,P.dual_involutive]; exact star_ne_zero.mpr n⟩
  product := by
    intro i j k a b r
    exact mem_active.mpr ⟨_,h.product h.indicator_mem h.indicator_mem,
      (P.convolution_ne_iff (indicator_nonneg _) (indicator_nonneg _) k).mpr
        ⟨i,j,indicator_ne_zero.mpr a,indicator_ne_zero.mpr b,r⟩⟩

theorem hull_biprojection (m : P.weights.Multiplicative) :
    P.Biprojection (indicator (active S)) :=
  h.closed_active.biprojection m

theorem recovered_iff :
    (∃ b, P.Biprojection b ∧ S = coordinateIdeal (Function.support b)) ↔
      S = coordinateIdeal (active S) ∧ P.Biprojection (indicator (active S)) := by
  constructor
  · rintro ⟨b,hb,rfl⟩
    rw [active_coordinateIdeal,show indicator (Function.support b) = b from
      supportProj_eq hb.projection]
    exact ⟨rfl,hb⟩
  rintro ⟨a,b⟩
  exact ⟨_,b,by rw [support_indicator]; exact a⟩

end IsFusionSubalgebra

def FusionSubalgebras (P : FusionBialgebra I A) :=
  {S : Submodule ℂ (I → ℂ) // P.IsFusionSubalgebra S}

def toBiprojection (m : P.weights.Multiplicative) (S : P.FusionSubalgebras) :
    {b // P.Biprojection b} :=
  ⟨_,S.property.hull_biprojection m⟩

def fromBiprojection (b : {b // P.Biprojection b}) : P.FusionSubalgebras :=
  ⟨coordinateIdeal (Function.support b.val),b.property.support.subalgebra⟩

theorem retract_biprojection (m : P.weights.Multiplicative) :
    Function.RightInverse (fromBiprojection (P := P)) (toBiprojection m) := by
  intro b
  apply Subtype.ext
  change indicator (active (coordinateIdeal (Function.support b.val))) = b.val
  rw [active_coordinateIdeal]
  exact supportProj_eq b.property.projection

theorem recover_subalgebra (m : P.weights.Multiplicative) (T : P.FusionSubalgebras) :
    fromBiprojection (toBiprojection m T) = T ↔ T.val = coordinateIdeal (active T.val) := by
  rw [← Subtype.val_inj]
  change coordinateIdeal (Function.support (indicator (active T.val))) = _ ↔ _
  rw [support_indicator,eq_comm]

end CatLib.FusionBialgebra
