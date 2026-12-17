/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 19:50:23 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrderedEdge
public import Mathlib.GroupTheory.FiniteAbelian.Basic

/-! # Ordered spheres at levels one and two

Interval twists generate the ordered quotient. Nested and disjoint
intervals commute already before quotienting. For crossing intervals
the product is also of order dividing the level. At level two this
makes every pair commute, so the quotient is finite.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Sphere
open ArtinBraid Disk Disk.Intervals Disk.Cuts BraidPadding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable (r n : ℕ)

private def intervals : Set (Ordered r n) :=
  {g | ∃ i j : ℕ, i < j ∧ j ≤ n ∧ projection r _ (between n i j) = g}

private theorem generate_intervals : Subgroup.closure (intervals r n) = ⊤ := by
  let L := (endpointPerm n).ker
  let P := Subgroup.closure (intervals r n)
  let U := P.comap (projection r L)
  have inc : (endpointPerm n).ker ≤ U.map L.subtype := by
    rw [pure_away]
    apply (Subgroup.closure_le _).mpr
    rintro g (h|⟨i,l,_,hi,rfl⟩)
    · have ho : OuterTwist g := h
      let x : L := ⟨g,ho.disk.pure⟩
      refine ⟨x,?_,rfl⟩
      change projection r L x ∈ P
      rw [show projection r L x = 1 from
        (QuotientGroup.eq_one_iff _).mpr (kill_outer r L x ho)]
      exact P.one_mem
    · by_cases e : l = 0
      · rw [e,twist]; exact Subgroup.one_mem _
      refine ⟨between n i (i+l),Subgroup.subset_closure ⟨i,i+l,by omega,hi,rfl⟩,?_⟩
      change (between n i (i+l)).val = _
      rw [between_val (by omega) hi,Nat.add_sub_cancel_left]
  apply top_unique
  intro g _
  obtain ⟨x,rfl⟩ := projection_surjective r L g
  obtain ⟨y,hy,hx⟩ := inc x.property
  obtain rfl : y = x := Subtype.ext hx
  exact hy

private theorem interval_period {x : Ordered r n} (hx : x ∈ intervals r n) : x^r = 1 := by
  obtain ⟨i,j,h,k,rfl⟩ := hx
  apply projection_period
  rw [between_val h k]
  exact interval_twist _ _ _ (by omega)

private theorem commute_of_period {G : Type} [Group G] {x y : G} (hr : 0 < r) (le : r ≤ 2)
    (hx : x^r = 1) (hy : y^r = 1) (h : (x*y)^r = 1) : Commute x y := by
  interval_cases r
  · rw [pow_one] at hx
    rw [hx]; exact Commute.one_left _
  · rw [sq] at hx hy h
    have e := inv_eq_of_mul_eq_one_right h
    rw [mul_inv_rev,inv_eq_of_mul_eq_one_right hy,inv_eq_of_mul_eq_one_right hx] at e
    exact e.symm

private theorem interval_commute (hr : 0 < r) (le : r ≤ 2) :
    (intervals r n).Pairwise Commute := by
  have step {i j k l : ℕ} (ij : i < j) (jn : j ≤ n) (kl : k < l) (ln : l ≤ n)
      (ik : i ≤ k) : Commute (projection r _ (between n i j)) (projection r _ (between n k l)) := by
    by_cases a : j ≤ k
    · apply Commute.map
      apply Subtype.ext
      rw [Subgroup.coe_mul,Subgroup.coe_mul,between_val ij jn,between_val kl ln]
      exact (Intervals.disjoint (strand_artin n) _ _ _ _ (by omega) (by omega)).eq
    by_cases b : l ≤ j
    · apply Commute.map
      apply Subtype.ext
      rw [Subgroup.coe_mul,Subgroup.coe_mul,between_val ij jn,between_val kl ln]
      exact (nested (strand_artin n) _ _ _ _ (by omega) ik (by omega)).eq
    by_cases c : i = k
    · apply Commute.symm
      apply Commute.map
      apply Subtype.ext
      rw [Subgroup.coe_mul,Subgroup.coe_mul,between_val ij jn,between_val kl ln]
      exact (nested (strand_artin n) _ _ _ _ (by omega) (by omega) (by omega)).eq
    exact commute_of_period r hr le (interval_period r n ⟨i,j,ij,jn,rfl⟩)
      (interval_period r n ⟨k,l,kl,ln,rfl⟩) (Hodge.Packets.between_overlap r (by omega) (by omega)
        (by omega) ln)
  rintro _ ⟨i,j,ij,jn,rfl⟩ _ ⟨k,l,kl,ln,rfl⟩ _
  rcases le_total i k with h|h
  · exact step ij jn kl ln h
  · exact (step kl ln ij jn h).symm

theorem finite_ordered (hr : 0 < r) (le : r ≤ 2) : Finite (Ordered r n) := by
  have com := Subgroup.isMulCommutative_closure (interval_commute r n hr le)
  rw [generate_intervals] at com
  let : CommGroup (Ordered r n) := {
    __ := (inferInstance : Group (Ordered r n))
    mul_comm := fun x y => setLike_mul_comm (Subgroup.mem_top x) (Subgroup.mem_top y) }
  let : Group.FG (Ordered r n) := by
    refine Group.fg_iff.mpr ⟨intervals r n,generate_intervals r n,?_⟩
    let f (p : Fin (n+1) × Fin (n+1)) := projection r _ (between n p.1 p.2)
    apply (Set.finite_range f).subset
    rintro _ ⟨i,j,ij,jn,rfl⟩
    exact ⟨(⟨i,by omega⟩,⟨j,by omega⟩),rfl⟩
  apply CommGroup.finite_of_fg_isMulTorsion
  intro x
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨r,hr,?_⟩
  have hx : x ∈ Subgroup.closure (intervals r n) := by rw [generate_intervals]; trivial
  induction hx using Subgroup.closure_induction with
  | mem g hg => exact interval_period r n hg
  | one => exact one_pow _
  | mul x y _ _ a b => rw [mul_pow,a,b,one_mul]
  | inv x _ a => rw [inv_pow,a,inv_one]

end CatLib.Frobenius.Sphere
