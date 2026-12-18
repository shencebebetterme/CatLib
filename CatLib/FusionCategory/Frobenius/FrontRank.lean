/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 08:31:20 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FrontTest
public import CatLib.FusionCategory.Frobenius.BandRank

/-! # Counting packets in the image of the first short diagonal -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord
open ArtinBraid Disk Disk.Intervals Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {n r : ℕ} {S : Finset ℕ}
    {B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)} [FiniteDimensional ℂ B]
    {β : cocycles₁ B} {x : S → B}
local notation "T" => bothEnds (S := S) n r
local notation "F" => delta (homogeneous β)

open ArcIndex

namespace WindowWitness
variable (w : WindowWitness B β x)
include w

theorem front_count (size : 6 ≤ S.card) {a c z : S} (ac : a < c)
    (ends : ∀ u : S, a ≤ u ∧ u ≤ z)
    (L : Submodule ℂ (B × ℂ)) (sub : L ≤ LinearMap.range (F a c)) (I : Finset S)
    (h : ∀ i ∈ I, ∃ y ∈ L, y ≠ 0 ∧
      ∀ u v p q : S, c ≤ u → Gap u v → v ≤ p → (Gap p q ∨ p = z ∧ q = a) → i ≠ u → i ≠ p →
        reverseBand (strand n) u.val v.val p.val q.val ∈ braidLift (stabilizes (homogeneous β) y)) :
    I.card ≤ 2 * finrank ℂ L := by
  refine two_support (fun i y => ∀ u v p q : S, c ≤ u → Gap u v → v ≤ p →
    (Gap p q ∨ p = z ∧ q = a) → i ≠ u → i ≠ p →
    reverseBand (strand n) u.val v.val p.val q.val ∈ braidLift (stabilizes (homogeneous β) y))
    L I h ?_
  intro y hy nz
  obtain ⟨u,v,p,q,cu,uv,vp,pq,miss⟩ := w.front_test size ac ends (sub hy) nz
  obtain ⟨A,hit,keep⟩ := lift_test _ miss (reverse_top r w.ok u v p q)
  exact ⟨u,p,A,hit,fun i z a b fix => keep z (fix _ _ _ _ cu uv vp pq a b)⟩

theorem front_rank (size : 6 ≤ S.card) {a b c t z : S} (ab : Gap a b) (bc : Gap b c)
    (tz : Gap t z) (ends : ∀ u : S, a ≤ u ∧ u ≤ z) :
    S.card ≤ 2 * finrank ℂ ↥(LinearMap.range (F a c) ⊓ LinearMap.ker (F a t)) + 4 := by
  let I : Finset S := Finset.univ \ {a,b,t,z}
  have count := w.front_count size (ab.lt.trans bc.lt) ends _ (inf_le_left (b := LinearMap.ker (F a t))) I (by
    intro i hi
    simp [I] at hi
    have ci : c ≤ i := by
      have := (ends i).1
      have := ab.out i
      have := bc.out i
      grind
    have l : i < t := by
      have := (ends i).2
      have := tz.out i
      grind
    obtain ⟨k,ik,kt⟩ := next_gap l
    exact w.front_vector ab bc tz.lt.le ci ik kt)
  have bound : (Finset.univ : Finset S).card ≤ I.card + ({a,b,t,z} : Finset S).card :=
    Finset.card_le_card_sdiff_add_card
  rw [Finset.card_univ,Fintype.card_coe] at bound
  have := Finset.card_insert_le a ({b,t,z} : Finset S)
  have triple : ({b,t,z} : Finset S).card ≤ 3 := Finset.card_le_three
  omega

/-- One vector for each packet opposite the first short diagonal,
including the packet through infinity. -/
theorem opposite_vector {a b c z i : S} (ab : Gap a b) (bc : Gap b c)
    (ends : ∀ u : S, a ≤ u ∧ u ≤ z) (ci : c ≤ i) :
    ∃ y ∈ LinearMap.range (F a c), y ≠ 0 ∧
      ∀ u v p q : S, c ≤ u → Gap u v → v ≤ p → (Gap p q ∨ p = z ∧ q = a) → i ≠ u → i ≠ p →
        reverseBand (strand n) u.val v.val p.val q.val ∈ braidLift (stabilizes (homogeneous β) y) := by
  have ac := ab.lt.trans bc.lt
  rcases (ends i).2.eq_or_lt with rfl|l
  · refine ⟨_,⟨(x a,1),rfl⟩,(w.short ab bc).1,?_⟩
    intro u v p q cu uv vp pq _ np
    have g : Gap p q := pq.resolve_right (fun h => np h.1.symm)
    have cv := cu.trans uv.lt.le
    have cp := cv.trans vp
    have cq := cp.trans g.lt.le
    have fix (s t : S) (cs : c ≤ s) (ct : c ≤ t) :
        chordTwist (strand n) s.val t.val ∈
          braidLift (stabilizes (homogeneous β) (F a c (x a,1))) := by
      apply chord_lift _ w.ok (u := s) (v := t)
      have comm : Commute (F s t) (F a c) :=
        (((commute_of_separated w.ok (show Separated s t a c by unfold Separated; grind)).map
          (homogeneous β)).sub_left (Commute.one_left _)).sub_right (Commute.one_right _)
      apply sub_eq_zero.mp (show F s t (F a c (x a,1)) = 0 from ?_)
      rw [← End.mul_apply,comm.eq,End.mul_apply,w.support s t a (ac.trans_le cs).ne
        (ac.trans_le ct).ne,map_zero]
    apply reverse_mem
    rintro s t (rfl|rfl) (rfl|rfl)
    · exact fix u p cu cp
    · exact fix u q cu cq
    · exact fix v p cv cp
    exact fix v q cv cq
  obtain ⟨k,ik,kz⟩ := next_gap l
  obtain ⟨y,h,nz,f⟩ := w.front_vector ab bc (le_refl z) ci ik kz
  exact ⟨y,h.1,nz,f⟩

theorem first_rank (size : 6 ≤ S.card) {a b c z : S} (ab : Gap a b) (bc : Gap b c)
    (ends : ∀ u : S, a ≤ u ∧ u ≤ z) :
    S.card ≤ 2 * imageDim (F a c) + 2 := by
  have ac := ab.lt.trans bc.lt
  let I : Finset S := Finset.univ \ {a,b}
  have count := w.front_count size ac ends _ le_rfl I (by
    intro i hi
    simp [I] at hi
    have ci : c ≤ i := by
      have := (ends i).1
      have := ab.out i
      have := bc.out i
      grind
    exact w.opposite_vector ab bc ends ci)
  have bound : (Finset.univ : Finset S).card ≤ I.card + ({a,b} : Finset S).card :=
    Finset.card_le_card_sdiff_add_card
  rw [Finset.card_univ,Fintype.card_coe] at bound
  have pair : ({a,b} : Finset S).card ≤ 2 := Finset.card_le_two
  unfold imageDim
  omega

end WindowWitness
end CatLib.Frobenius.External.Chord
