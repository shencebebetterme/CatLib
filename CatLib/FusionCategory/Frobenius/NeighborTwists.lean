/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 01:34:25 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AffineIrreducible
public import CatLib.FusionCategory.Frobenius.PacketDetectionNormal

/-! # Detecting a boundary class when neighboring short twists commute -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord
open Sphere Disk.Cuts Boundary AffineImage TwistQuotient groupCohomology Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {n r : ℕ} {S : Finset ℕ}
local notation "T" => bothEnds (S := S) n r
local notation "P" => orderedMoving (n := n) r 1 S

def DetectsPackets {G : Type} [Group G] (f : P →* G) : Prop :=
  ∀ {p q : S}, Gap p q → ∀ x y : S,
    (∀ i : S, Commute (f (T x y)) (f (packetStep n r p q i))) → f (T x y) = 1

theorem detects_packets (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)) [FiniteDimensional ℂ B]
    (hr : 0 < r) (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (irr : B.ρ.IsIrreducible) (b : cocycles₁ B)
    (hb : ∀ f : OrderedFace n S, TrivialAlong b (f.cut r).subtype)
    (bad : H1π B b ≠ 0) : DetectsPackets (send b) := by
  intro p q gap x y h
  have := packet_normal ok gap hr
  have d : ¬ ∃ v : B, packet n r p q ≤ fixesNegative b v := by
    rintro ⟨v,hv⟩
    exact bad (packet_detect B b ok size hb hr irr gap _ (fun i => hv (motion_mem i)))
  obtain ⟨v,hv⟩ := local_edges B b ok size hb {x.val,y.val}
    (lt_of_le_of_lt Finset.card_le_two (by omega))
  have a : T x y ∈ fixesNegative b v := by
    rcases lt_trichotomy x y with e|e|e
    · rw [both_lt e]; exact hv x y e (by simp) (by simp)
    · rw [e,both_self]; exact Subgroup.one_mem _
    rw [both_swap,both_lt e]; exact hv y x e (by simp) (by simp)
  apply centralizer_trivial b _ irr d _ v a
  have le : packet n r p q ≤ (Subgroup.centralizer {send b (T x y)}).comap (send b) := by
    rw [packet,Subgroup.closure_le]
    rintro _ ⟨i,rfl⟩
    exact Subgroup.mem_centralizer_singleton_iff.mpr (h i).symm.eq
  exact fun g hg => (Subgroup.mem_centralizer_singleton_iff.mp (le hg)).symm

variable {G : Type} [Group G] {f : orderedMoving (n := n) r 1 S →* G}
    (ok : S ⊆ Finset.Icc 1 n)
include ok

theorem DetectsPackets.side (detect : DetectsPackets f) {x y : S} (a : Gap x y) : f (T x y) = 1 := by
  refine detect a _ _ ?_
  intro i
  rw [packetStep,map_mul,map_inv]
  apply Commute.mul_right
  · exact (commute_of_separated ok (by unfold Separated; grind)).map f
  exact ((commute_of_separated ok (by unfold Separated; grind)).map f).inv_right

theorem DetectsPackets.neighbors (detect : DetectsPackets f) {x y z w : S} (a : Gap x y) (b : Gap y z) (c : Gap z w)
    (h : Commute (f (T x z)) (f (T y w))) : f (T x z) = 1 ∧ f (T y w) = 1 := by
  have l := a.lt
  have m := b.lt
  have t := c.lt
  constructor
  · refine detect c _ _ ?_
    intro i
    rw [packetStep,map_mul,map_inv]
    have e := a.out i
    have j := b.out i
    apply Commute.mul_right
    · exact (commute_of_separated ok (by unfold Separated; grind)).map f
    apply Commute.inv_right
    by_cases s : i = y
    · subst i; exact h
    exact (commute_of_separated ok (by unfold Separated; grind)).map f
  refine detect a _ _ ?_
  intro i
  rw [packetStep,map_mul,map_inv]
  have e := b.out i
  have j := c.out i
  apply Commute.mul_right
  · by_cases s : i = z
    · subst i; rw [both_swap n r z x]; exact h.symm
    exact (commute_of_separated ok (by unfold Separated; grind)).map f
  exact ((commute_of_separated ok (by unfold Separated; grind)).map f).inv_right

theorem DetectsPackets.inside (detect : DetectsPackets f) {x y p q : S} (a : x < p) (b : Gap p q) (c : q < y)
    (u : f (packetStep n r p q x) = 1) (v : f (packetStep n r p q y) = 1) :
    f (T x y) = 1 := by
  refine detect b _ _ ?_
  intro i
  have l := b.lt
  have m := b.out i
  by_cases s : i < x ∨ y < i
  · have e : T y x * packetStep n r p q i * (T y x)⁻¹ =
        packetStep n r p q y * (packetStep n r p q x)⁻¹ * packetStep n r p q i *
          (packetStep n r p q y)⁻¹ * packetStep n r p q x := by
      apply crossing_motion ok
      grind
    rw [both_swap n r y x] at e
    have t := congrArg f e
    simp only [map_mul,map_inv,u,v,inv_one,mul_one,one_mul] at t
    exact mul_inv_eq_iff_eq_mul.mp t
  rw [packetStep,map_mul,map_inv]
  apply Commute.mul_right
  · exact (commute_of_separated ok (by unfold Separated; grind)).map f
  exact ((commute_of_separated ok (by unfold Separated; grind)).map f).inv_right

end CatLib.Frobenius.External.Chord
