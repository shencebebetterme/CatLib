/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 06:06:23 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketCovector
public import CatLib.FusionCategory.Frobenius.LongChord

/-! # What a boundary class forces on two adjacent short diagonals -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {n r : ℕ} {S : Finset ℕ}
    {B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)} [FiniteDimensional ℂ B]
    {b : cocycles₁ B} {x : S → B}
local notation "T" => bothEnds (S := S) n r
local notation "F" => delta (homogeneous b)
local notation "v" => (fun i => (x i,(1 : ℂ)))

structure WindowWitness (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
    (b : cocycles₁ B) (x : S → B) : Prop where
  level : 0 < r
  ok : S ⊆ Finset.Icc 1 n
  size : 5 ≤ S.card
  irr : B.ρ.IsIrreducible
  localize : ∀ f : OrderedFace n S, TrivialAlong b (f.cut r).subtype
  fail : H1π B b ≠ 0
  omitMark : ∀ k i j : S, i ≠ k → j ≠ k → bothEnds n r i j ∈ fixesNegative b (x k)

namespace WindowWitness
variable (w : WindowWitness B b x)
include w

omit [FiniteDimensional ℂ B] in
theorem support (i j k : S) (a : k ≠ i) (c : k ≠ j) : F i j (v k) = 0 :=
  (zero_iff b _ _).mpr (w.omitMark k i j a.symm c.symm)

omit [FiniteDimensional ℂ B] in
theorem reaches_next (i : S) {p q : S} (g : CyclicGap p q) (a : p ≠ i) (c : q ≠ i) :
    ∃ j, (j = p ∨ j = q) ∧ F i j (v i) ≠ 0 := by
  by_contra! t
  apply w.fail
  apply packet_detect_next B b w.ok w.size w.localize w.level w.irr g (x i)
  intro j
  by_cases e : j = i
  · subst j
    exact (fixesNegative b _).mul_mem ((zero_iff b _ _).mp (t p (.inl rfl)))
      ((fixesNegative b _).inv_mem ((zero_iff b _ _).mp (t q (.inr rfl))))
  exact (fixesNegative b _).mul_mem (w.omitMark i j p e a)
    ((fixesNegative b _).inv_mem (w.omitMark i j q e c))

omit [FiniteDimensional ℂ B] in
theorem reaches (i : S) {p q : S} (g : Gap p q) (a : p ≠ i) (c : q ≠ i) :
    ∃ j, (j = p ∨ j = q) ∧ F i j (v i) ≠ 0 :=
  w.reaches_next i (.inl g) a c

theorem edge_zero {i j : S} (h : Gap i j) : F i j = 0 := by
  have detect : DetectsPackets (send b) :=
    detects_packets B w.level w.ok w.size w.irr b w.localize w.fail
  have eq : homogeneous b (T i j) = homogeneous b 1 :=
    (same b).mpr ((detect.side w.ok h).trans (map_one _).symm)
  simp only [delta,eq,map_one,sub_self]

omit [FiniteDimensional ℂ B] in
theorem rules : PairLaws F := laws w.ok (homogeneous b) w.level

theorem short {i m j : S} (a : Gap i m) (d : Gap m j) :
    F i j (v i) ≠ 0 ∧ F i j (v j) ≠ 0 := by
  have f := a.lt
  have g := d.lt
  constructor
  · obtain ⟨u,rfl|rfl,h⟩ := w.reaches i d (by grind) (by grind)
    · simp [w.edge_zero a] at h
    exact h
  rw [w.rules.symm]
  obtain ⟨u,rfl|rfl,h⟩ := w.reaches j a (by grind) (by grind)
  · exact h
  rw [w.rules.symm j u,w.edge_zero d,LinearMap.zero_apply] at h
  contradiction

theorem kills {i j k l t : S} (thin : Thin (F i j)) (hit : F i j (v t) ≠ 0)
    (ne : t ≠ k) (ne' : t ≠ l) (sep : Separated i j k l) :
    F i j * F k l = 0 ∧ F k l * F i j = 0 := by
  have comm : Commute (F i j) (F k l) :=
    (((commute_of_separated w.ok sep).map (homogeneous b)).sub_left (Commute.one_left _)).sub_right
      (Commute.one_right _)
  have a : F k l * F i j = 0 := thin.kill hit (by
    rw [← End.mul_apply,← comm.eq,End.mul_apply,w.support k l t ne ne',map_zero])
  exact ⟨comm.eq.trans a,a⟩

theorem extend {y j z m p q : S} (e : Extension n r y j z m p q)
    (thin : Thin (F y j)) (hy : F y j (v y) ≠ 0) (hj : F y j (v j) ≠ 0) :
    F y z (v y) ≠ 0 := by
  apply e.long_of_kill w.level w.ok w.size w.irr b w.localize w.fail v w.support _ hy
  intro k hk
  exact kill_apply (w.kills thin hj e.distinct (e.out k hk).2.1.symm
    (by unfold Separated; grind)).2 _

theorem rank {i j t : S} (h : Thin (B.ρ (T i j) - 1)) (a : t ≠ i) (d : t ≠ j) :
    Thin (F i j) :=
  thin_homogeneous B b (w.omitMark t i j a.symm d.symm) h

theorem cannot_kill {i m j p q : S} (a : Gap i m) (c : Gap m j)
    (g : Gap p q) (out : ∀ t, t = p ∨ t = q → t ≠ i ∧ t ≠ m ∧ t ≠ j)
    (thin : Thin (F i j)) (u : F i j * F m p = 0) (z : F i j * F m q = 0) : False := by
  have hit := w.short a c
  have kill (k t : S) (ht : t = p ∨ t = q) : F i j * F k t = 0 := by
    by_cases e : k = m
    · subst k; rcases ht with rfl|rfl <;> assumption
    have f := out t ht
    have sep : Separated i j k t := by
      have := a.out k
      have := c.out k
      have := a.out t
      have := c.out t
      have := a.lt
      have := c.lt
      unfold Separated
      grind
    by_cases eq : i = k
    · exact (w.kills thin hit.2 (by have := a.lt; have := c.lt; grind) f.2.2.symm sep).1
    exact (w.kills thin hit.1 eq f.1.symm sep).1
  apply hit.1
  refine (packet_covector B b w.level w.ok w.size w.irr w.localize w.fail g (F i j) ?_
    (x i) (x m)).trans (w.support i j m a.lt.ne.symm c.lt.ne)
  intro k
  apply LinearMap.ext
  intro y
  rw [End.mul_apply,packetStep,map_mul,End.mul_apply]
  exact (kill_fixed (homogeneous b) (kill k p (.inl rfl)) _).trans
    (kill_inv (homogeneous b) (kill k q (.inr rfl)) y)

end WindowWitness
end CatLib.Frobenius.External.Chord
