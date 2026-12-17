/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 21:15:29 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketDetection
public import CatLib.FusionCategory.Frobenius.OrderedBoundary
public import CatLib.FusionCategory.Frobenius.CollisionTree
import Mathlib.Tactic.FinCases

/-! # Three boundary curves detect first cohomology on the five-point sphere

The chamber comparison already implies the boundary input here. There
are no reordering or finite-cover choices needed for the three curves.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open ArtinBraid BraidPadding Sphere Disk Disk.Intervals Disk.Cuts Hodge Hodge.Polygon
open Boundary groupCohomology TwistQuotient
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {n r : ℕ}

theorem reorder_one (g : Ordered r n) : reorder r 1 g = g := by
  obtain ⟨a,rfl⟩ := projection_surjective r _ g
  change projection r _ (reorderPure 1 a) = _
  apply congrArg (projection r _)
  exact Subtype.ext (show 1 * a.val * (1 : GroupOn n)⁻¹ = a.val by simp)

theorem orderedMoving_top (n r : ℕ) :
    orderedMoving (n := n) r 1 (Finset.Icc 1 n) = ⊤ := by
  let K := orderedMoving (n := n) r 1 (Finset.Icc 1 n)
  let L := (endpointPerm n).ker
  have le : L ≤ (K.comap (projection r L)).map L.subtype := by
    apply le_trans (pure_away n).le
    apply (Subgroup.closure_le _).mpr
    rintro g (h|⟨i,l,lo,hi,rfl⟩)
    · let t : L := ⟨g,(OuterTwist.disk h).pure⟩
      have ht : projection r L t = 1 := (QuotientGroup.eq_one_iff _).mpr (kill_outer r L _ h)
      exact ⟨t,show projection r L t ∈ K by rw [ht]; exact K.one_mem,rfl⟩
    by_cases e : l = 0
    · rw [e,twist]; exact Subgroup.one_mem _
    have hx : (between n i (i+l)).val = twist (strand n) i l := by
      rw [between_val (by omega) hi,Nat.add_sub_cancel_left]
    exact ⟨between n i (i+l),Subgroup.subset_closure ⟨i,Finset.mem_Icc.mpr ⟨lo,by omega⟩,
      i+l,Finset.mem_Icc.mpr ⟨by omega,hi⟩,by omega,reorder_one _⟩,hx⟩
  apply top_unique
  intro x _
  obtain ⟨y,rfl⟩ := projection_surjective r L x
  obtain ⟨z,hz,he⟩ := le y.property
  obtain rfl : z = y := Subtype.ext he
  exact hz

namespace Five
def chart : Packets 5 where
  cut i := i.val+1
  positive := by decide
  ordered := fun _ _ h => Nat.succ_lt_succ h
  bound := by decide

def curves (r : ℕ) : Fin 3 → (Ordered r 4 →* Ordered r 5) :=
  ![chart.edge r side0,chart.edge r side1,chart.edge r side3]

theorem generate (K : Subgroup (Ordered r 5))
    (h : ∀ d ∈ ({P,Q,R,S₀,T} : Finset Diagonal), chart.loopAt r d ∈ K) : ⊤ ≤ K := by
  rw [← orderedMoving_top 5 r,orderedMoving,Subgroup.closure_le]
  rintro _ ⟨i,hi,j,hj,ij,rfl⟩
  rw [reorder_one]
  obtain ⟨a,c⟩ := Finset.mem_Icc.mp hi
  obtain ⟨b,d⟩ := Finset.mem_Icc.mp hj
  by_cases e : j = i+1
  · have eq : between 5 i j = 1 := by
      apply Subtype.ext
      rw [between_val ij d,show j-i = 1 by omega,twist_one]; rfl
    rw [eq,map_one]
    exact K.one_mem
  by_cases e' : i = 1 ∧ j = 5
  · obtain ⟨rfl,rfl⟩ := e'
    have ho : OuterTwist (between 5 1 5).val := by
      rw [between_val (by decide) (by decide)]
      change OuterTwist (twist (strand (4+1)) (0+1) 4)
      rw [← addStrand_interval 0 4 (by decide),full_interval]
      exact .complement 4
    rw [show projection r _ (between 5 1 5) = 1 from
      (QuotientGroup.eq_one_iff _).mpr (kill_outer r _ _ ho)]
    exact K.one_mem
  have cases : (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 5) ∨ (i = 1 ∧ j = 4) ∨
      (i = 3 ∧ j = 5) ∨ (i = 2 ∧ j = 4) := by omega
  rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h P (by decide)
  · exact h Q (by decide)
  · exact h R (by decide)
  · exact h S₀ (by decide)
  · exact h T (by decide)

theorem joint (forms : OrderedFormsAt r) : JointRestriction (curves r) := by
  intro B _ ss b hb
  obtain ⟨S,ch⟩ := forms B
  obtain ⟨v,hv⟩ := ch.detect (ρ := B.ρ) le_rfl ss chart b
    ((trivialAlong_iff _ _).mpr (hb 0)) ((trivialAlong_iff _ _).mpr (hb 1))
    ((trivialAlong_iff _ _).mpr (hb 2))
  have le := generate (fixesNegative b v) hv
  exact (H1π_eq_zero_iff b).mpr ⟨v,funext fun g => le (Subgroup.mem_top g)⟩

private def inside (U : Finset ℕ) (x : Diagonal) : Prop :=
  chart.cut x.1 ∈ U ∧ chart.cut x.2 ∈ U ∧ chart.cut x.1 < chart.cut x.2

private theorem on_branch {s x y : Diagonal} (e : Edge s x y) (U : Finset ℕ)
    (hx : inside U x) (hy : inside U y) :
    (chart.edge r e).range ≤ orderedMoving r 1 U := by
  let K := orderedMoving (n := 5) r 1 U
  have mem (d : Diagonal) (hd : inside U d) : chart.loopAt r d ∈ K :=
    Subgroup.subset_closure ⟨_,hd.1,_,hd.2.1,hd.2.2,reorder_one _⟩
  have le : ⊤ ≤ K.comap (chart.edge r e) := by
    rw [← Four.generate,Subgroup.closure_le]
    rintro _ (rfl|rfl|h)
    · change chart.edge r e (Four.zero r) ∈ K
      rw [(chart.endpoints r e).1]
      exact mem x hx
    · change chart.edge r e (Four.one r) ∈ K
      rw [(chart.endpoints r e).2]
      exact mem y hy
    exact h.elim
  rintro _ ⟨g,rfl⟩
  exact le (Subgroup.mem_top g)

theorem cover (j : Fin 3) :
    ∃ i k, Proper (Finset.Icc 1 5) i k ∧ (curves r j).range ≤
      orderedMoving r 1 (inner (Finset.Icc 1 5) i k) ⊔
      orderedMoving r 1 (outer (Finset.Icc 1 5) i k) := by
  fin_cases j
  · refine ⟨3,5,by unfold Proper; decide,le_sup_of_le_right ?_⟩
    exact on_branch side0 _ (by unfold inside; decide) (by unfold inside; decide)
  · refine ⟨2,4,by unfold Proper; decide,le_sup_of_le_right ?_⟩
    exact on_branch side1 _ (by unfold inside; decide) (by unfold inside; decide)
  · refine ⟨2,5,by unfold Proper; decide,le_sup_of_le_left ?_⟩
    exact on_branch side3 _ (by unfold inside; decide) (by unfold inside; decide)

end Five

theorem OrderedFormsAt.boundary_five (forms : OrderedFormsAt r) : OrderedBoundaryAt 5 r := by
  intro S ok size
  have eq := Finset.eq_of_subset_of_card_le ok
    (show (Finset.Icc 1 5).card ≤ S.card from le_trans (by decide : (Finset.Icc 1 5).card ≤ 5) size)
  subst S
  refine ⟨Ordered r 5,inferInstance,MonoidHom.id _,Fin 3,fun _ => Ordered r 4,
    fun _ => inferInstance,Five.curves r,?_,Five.joint forms,?_⟩
  · rw [orderedMoving_top]
    exact top_unique fun g _ => ⟨g,rfl⟩
  intro j
  obtain ⟨i,k,h,le⟩ := Five.cover (r := r) j
  exact ⟨1,_,i,k,Finset.Subset.refl _,rfl,h,le⟩

end CatLib.Frobenius.External
