/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 08:17:27 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BandGeneration
public import CatLib.FusionCategory.Frobenius.ShortProducts
public import CatLib.FusionCategory.Frobenius.SixEquality
public import CatLib.FusionCategory.Frobenius.DiagonalRank

/-! # Counting the interior packets in the image of an outer short twist

A nonzero vector in this image is moved by some pair of packets.
Imposing that pair's fixed-space equation removes at most two of
the distinguished vectors and costs at least one dimension.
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

open ArcIndex

theorem outer_marks (size : 6 ≤ S.card) :
    ∃ a t z : S, a < t ∧ Gap t z ∧ ∀ u : S, a ≤ u ∧ u ≤ z := by
  let f := S.orderIsoOfFin rfl
  let a := f ⟨0,by omega⟩
  let t := f ⟨S.card-2,by omega⟩
  let z := f ⟨S.card-1,by omega⟩
  have ha : pos a = 0 := congrArg Fin.val (f.symm_apply_apply _)
  have ht : pos t = S.card-2 := congrArg Fin.val (f.symm_apply_apply _)
  have hz : pos z = S.card-1 := congrArg Fin.val (f.symm_apply_apply _)
  refine ⟨a,t,z,(ArcIndex.lt _ _).mpr (by omega),consecutive_pos (by omega),fun u => ?_⟩
  have := below u
  rw [ArcIndex.le,ArcIndex.le]
  omega

theorem two_support {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (P : S → V → Prop) (L : Submodule ℂ V) (I : Finset S)
    (h : ∀ i ∈ I, ∃ y ∈ L, y ≠ 0 ∧ P i y)
    (test : ∀ y ∈ L, y ≠ 0 → ∃ (u p : S) (A : End ℂ V), A y ≠ 0 ∧
      ∀ i z, i ≠ u → i ≠ p → P i z → A z = 0) :
    I.card ≤ 2 * finrank ℂ L := by
  induction d : finrank ℂ L using Nat.strong_induction_on generalizing L I with
  | h d ih =>
    rcases I.eq_empty_or_nonempty with rfl|⟨i,hi⟩
    · simp
    obtain ⟨y,hy,nz,_⟩ := h i hi
    obtain ⟨u,p,A,hit,keep⟩ := test y hy nz
    have lt : L ⊓ LinearMap.ker A < L := lt_iff_le_not_ge.mpr
      ⟨inf_le_left,fun le => hit (le hy).2⟩
    have dim := Submodule.finrank_lt_finrank_of_lt lt
    have small := ih _ (dim.trans_eq d) (L ⊓ LinearMap.ker A) (I \ {u,p}) (by
      intro j hj
      obtain ⟨hj,g⟩ := Finset.mem_sdiff.mp hj
      simp at g
      obtain ⟨z,hz,nz',fix⟩ := h j hj
      exact ⟨z,⟨hz,keep j z g.1 g.2 fix⟩,nz',fix⟩) (fun y hy => test y hy.1) rfl
    have bound : I.card ≤ (I \ {u,p}).card + ({u,p} : Finset S).card :=
      Finset.card_le_card_sdiff_add_card
    have pair : ({u,p} : Finset S).card ≤ 2 := Finset.card_le_two
    omega

namespace WindowWitness
variable (w : WindowWitness B β x)
include w

theorem band_count {a t : S} (at' : a < t)
    (L : Submodule ℂ (B × ℂ)) (sub : L ≤ LinearMap.range (F a t)) (I : Finset S)
    (h : ∀ i ∈ I, ∃ y ∈ L, y ≠ 0 ∧
      ∀ u v p q : S, Gap u v → v ≤ p → Gap p q → q ≤ t → i ≠ u → i ≠ p →
        band n u.val v.val p.val q.val ∈ braidLift (stabilizes (homogeneous β) y)) :
    I.card ≤ 2 * finrank ℂ L := by
  refine two_support (fun i y => ∀ u v p q : S, Gap u v → v ≤ p → Gap p q → q ≤ t →
    i ≠ u → i ≠ p → band n u.val v.val p.val q.val ∈ braidLift (stabilizes (homogeneous β) y))
    L I h ?_
  intro y hy nz
  obtain ⟨u,v,p,q,uv,vp,pq,qt,miss⟩ := w.band_test at' (sub hy) nz
  obtain ⟨A,hit,keep⟩ := lift_test _ miss (band_in_top r w.ok uv vp pq)
  exact ⟨u,p,A,hit,fun i z a b fix => keep z (fix _ _ _ _ uv vp pq qt a b)⟩

theorem outer_rank (size : 6 ≤ S.card) {a t z : S} (at' : a < t) (tz : Gap t z)
    (ends : ∀ u : S, a ≤ u ∧ u ≤ z) :
    S.card ≤ 2 * imageDim (B.ρ (T a t) - 1) + 2 := by
  have zero : F a t (x z,1) = 0 := w.support a t z (at'.trans tz.lt).ne.symm tz.lt.ne.symm
  have lin (u : B) : F a t (u,0) = ((B.ρ (T a t) - 1) u,0) := by
    change (B.ρ _ u - (0 : ℂ) • β _,(0 : ℂ)) - (u,0) = (B.ρ _ u - u,0)
    simp
  rw [← imageDim_eq zero lin]
  let I : Finset S := Finset.univ \ {t,z}
  have count := w.band_count at' _ le_rfl I (by
    intro i hi
    simp [I] at hi
    have l : i < t := by
      have := tz.out i
      have := (ends i).2
      grind
    obtain ⟨k,ik,kt⟩ := next_gap l
    exact w.band_vector size at' tz ends ik kt)
  have bound : (Finset.univ : Finset S).card ≤ I.card + ({t,z} : Finset S).card :=
    Finset.card_le_card_sdiff_add_card
  rw [Finset.card_univ,Fintype.card_coe] at bound
  have pair : ({t,z} : Finset S).card ≤ 2 := Finset.card_le_two
  unfold imageDim
  omega

theorem packet_rank_bound (size : 6 ≤ S.card) : 5 * S.card ≤ 2 * finrank ℂ B + 18 := by
  obtain ⟨a,t,z,at',tz,ends⟩ := outer_marks size
  have h := w.outer_rank size at' tz ends
  unfold imageDim at h
  have := w.boundary_count size
  have := w.diagonal_rank size (by omega) a t
  omega

end WindowWitness
end CatLib.Frobenius.External.Chord

namespace CatLib.Frobenius.External
open Boundary Disk.Cuts Module groupCohomology

theorem boundary_bands {n r d : ℕ} {S : Finset ℕ}
    (hr : 0 < r) (ok : S ⊆ Finset.Icc 1 n)
    (size : 6 ≤ S.card) (rank : 2*d + 18 < 5*S.card) : FaceDetection n r S d := by
  intro B _ dim ss
  apply joint_of_irreducible_bounded (fun f : OrderedFace n S => (f.cut r).subtype) B ss
  intro C _ irr sub b hb
  by_contra bad
  choose x hx using Chord.omitted C b ok (by omega) hb
  have w : Chord.WindowWitness C b x := ⟨hr,ok,by omega,irr,hb,bad,hx⟩
  have := w.packet_rank_bound size
  omega

end CatLib.Frobenius.External
