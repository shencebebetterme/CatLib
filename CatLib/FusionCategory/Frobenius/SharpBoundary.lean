/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 07:34:05 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FanObstruction
public import CatLib.FusionCategory.Frobenius.IntervalCount

/-! # Excluding equality in the interval bound on at least seven marks

Among five successive short diagonals there cannot be two consecutive
ones of rank at most one. Thus two of rank at least two occur two
positions apart. They share a mark, so the opposite packet rules out
equality.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {n r : ℕ} {S : Finset ℕ}
    {B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)} [FiniteDimensional ℂ B]
    {β : cocycles₁ B} {x : S → B}
local notation "T" => bothEnds (S := S) n r
local notation "F" => delta (homogeneous β)
local notation "v" => (fun i => (x i,(1 : ℂ)))

open ArcIndex

theorem Gap.index {a b : S} (h : Gap a b) : pos a + 1 = pos b := by
  have l := (ArcIndex.lt a b).mp h.lt
  let f := S.orderIsoOfFin rfl
  have m : pos a+1 < S.card := (show pos a+1 ≤ pos b from l).trans_lt (below b)
  let i := f ⟨pos a+1,m⟩
  have eq : pos i = pos a+1 := congrArg Fin.val (f.symm_apply_apply _)
  have := h.out i
  rw [ArcIndex.le,ArcIndex.le] at this
  omega

theorem outside_five (size : 7 ≤ S.card) {a b c d e : S}
    (ab : Gap a b) (bc : Gap b c) (cd : Gap c d) (de : Gap d e) :
    ∃ p q : S, CyclicGap p q ∧ ∀ i, i = p ∨ i = q → i ≠ a ∧ i ≠ b ∧ i ≠ d ∧ i ≠ e := by
  have h := ab.index
  have j := bc.index
  have k := cd.index
  have l := de.index
  have small (i : S) (hi : i = a ∨ i = b ∨ i = d ∨ i = e) : idx a i ≤ 4 := by
    simp only [idx,ArcIndex.le]
    simp only [ArcIndex.eq] at hi
    split <;> omega
  refine ⟨_,_,step a (k := 5) (by omega) (by omega),fun i hi => ?_⟩
  have big : 4 < idx a i := by
    rcases hi with rfl|rfl <;> rw [at_point _ (by omega)] <;> omega
  have no := mt (small i) (not_le.mpr big)
  grind

theorem seven_marks (size : 7 ≤ S.card) :
    ∃ a b c d e f g : S, Gap a b ∧ Gap b c ∧ Gap c d ∧ Gap d e ∧ Gap e f ∧ Gap f g := by
  let u := S.orderIsoOfFin rfl
  let t : Fin 7 → S := u ∘ Fin.castLE size
  have gap (i j : Fin 7) (h : i.val+1 = j.val) : Gap (t i) (t j) := by
    have h₁ : pos (t i) = i.val := congrArg Fin.val (u.symm_apply_apply _)
    have h₂ : pos (t j) = j.val := congrArg Fin.val (u.symm_apply_apply _)
    exact ⟨(ArcIndex.lt _ _).mpr (by omega),fun x => by rw [ArcIndex.le,ArcIndex.le]; omega⟩
  exact ⟨_,_,_,_,_,_,_,gap 0 1 rfl,gap 1 2 rfl,gap 2 3 rfl,gap 3 4 rfl,gap 4 5 rfl,gap 5 6 rfl⟩

namespace WindowWitness
variable (w : WindowWitness B β x)
include w

theorem high_pair (size : 7 ≤ S.card) :
    ∃ a b c d e : S, Gap a b ∧ Gap b c ∧ Gap c d ∧ Gap d e ∧
      ¬ Thin (F a c) ∧ ¬ Thin (F c e) := by
  obtain ⟨a,b,c,d,e,f,g,ab,bc,cd,de,ef,fg⟩ := seven_marks size
  by_cases h : Thin (F c e)
  · exact ⟨_,_,_,_,_,bc,cd,de,ef,fun k => w.thin_neighbors bc cd de k h,
      w.thin_neighbors cd de ef h⟩
  by_cases t : Thin (F a c)
  · by_cases s : Thin (F e g)
    · exact ⟨_,_,_,_,_,bc,cd,de,ef,w.thin_neighbors ab bc cd t,
        fun k => w.thin_neighbors de ef fg k s⟩
    exact ⟨_,_,_,_,_,cd,de,ef,fg,h,s⟩
  exact ⟨_,_,_,_,_,ab,bc,cd,de,t,h⟩

theorem strict_interval_count (size : 7 ≤ S.card) : 2*S.card ≤ finrank ℂ B + 5 := by
  have dim := w.interval_count size
  by_contra! le
  obtain ⟨a,b,c,d,e,ab,bc,cd,de,h,t⟩ := w.high_pair size
  obtain ⟨p,q,pq,out⟩ := outside_five size ab bc cd de
  have bound (i j : S) (r : ¬ Thin (F i j)) : finrank ℂ (LinearMap.ker (F i j)) + 7 ≤ 2*S.card := by
    have u := LinearMap.finrank_range_add_finrank_ker (F i j)
    rw [finrank_prod,finrank_self] at u
    unfold Thin at r
    omega
  exact w.opposite_packet (by omega) ab bc cd de pq out
    (by rw [w.rules.symm]; exact bound a c h) (bound c e t) dim

end WindowWitness
end CatLib.Frobenius.External.Chord

namespace CatLib.Frobenius.External
open Boundary Disk.Cuts Module groupCohomology

theorem boundary_strict_intervals {n r d : ℕ} {S : Finset ℕ}
    (hr : 0 < r) (ok : S ⊆ Finset.Icc 1 n)
    (size : 7 ≤ S.card) (rank : d + 6 ≤ 2 * S.card) : FaceDetection n r S d := by
  intro B _ dim ss
  apply joint_of_irreducible_bounded (fun f : OrderedFace n S => (f.cut r).subtype) B ss
  intro C _ irr sub b hb
  by_contra bad
  choose x hx using Chord.omitted C b ok (by omega) hb
  have w : Chord.WindowWitness C b x := ⟨hr,ok,by omega,irr,hb,bad,hx⟩
  have := w.strict_interval_count size
  omega

end CatLib.Frobenius.External
