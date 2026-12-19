/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:22:48 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketTailBound

/-! # Simultaneous primitives on overlapping cuts -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {n r : ℕ} {S : Finset ℕ}
    {p q : S} (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "D" => packetStep (S := S) n r p q
local notation "N" => packet (n := n) r p q

local notation "T" => bothEnds (S := S) n r

/-- Differences of the omission primitives with a common origin. Each cut has
one primitive agreeing with every applicable omission on every shared twist. -/
structure Frame (p q : S) (u : B) (v : S → B) : Prop where
  tail : ∀ a d : S, q < a → a < d → B.ρ (T a d) u = u
  fixed : ∀ a d j : S, q < a → a < d → a ≠ j → d ≠ j → B.ρ (T a d) (v j) = v j
  overlap : ∀ a d j k : S, a ≠ j → d ≠ j → a ≠ k → d ≠ k →
    B.ρ (T a d) (v j - v k) = v j - v k
  motion : ∀ i ∈ active p q, ∀ j ∈ active p q, i ≠ j →
    B.ρ (packetStep n r p q i) (v j) - v j = u
  cuts : ∀ f : OrderedFace n S, ∃ w : B,
    (∀ a d j : S, T a d ∈ f.cut r → a ≠ j → d ≠ j → B.ρ (T a d) (w - v j) = w - v j) ∧
    (∀ i ∈ active p q, packetStep n r p q i ∈ f.cut r → B.ρ (packetStep n r p q i) w - w = u)

def frames (p q : S) : Submodule ℂ B where
  carrier := {u | ∃ v, Frame B p q u v}
  zero_mem' := by
    refine ⟨0,?_,?_,?_,?_,fun f => ⟨0,?_,?_⟩⟩ <;> intros <;> simp
  add_mem' := by
    rintro u t ⟨v,h⟩ ⟨z,g⟩
    refine ⟨v+z,fun a d qa ad => ?_,fun a d j qa ad aj dj => ?_,
      fun a d j k aj dj ak dk => ?_,fun i hi j hj ij => ?_,fun f => ?_⟩
    · rw [map_add,h.tail a d qa ad,g.tail a d qa ad]
    · rw [Pi.add_apply,map_add,h.fixed a d j qa ad aj dj,g.fixed a d j qa ad aj dj]
    · rw [Pi.add_apply,Pi.add_apply,add_sub_add_comm,map_add,h.overlap a d j k aj dj ak dk,
        g.overlap a d j k aj dj ak dk]
    · rw [Pi.add_apply,map_add,add_sub_add_comm,h.motion i hi j hj ij,g.motion i hi j hj ij]
    obtain ⟨w,w₁,w₂⟩ := h.cuts f
    obtain ⟨y,y₁,y₂⟩ := g.cuts f
    refine ⟨w+y,fun a d j m aj dj => ?_,fun i hi m => ?_⟩
    · rw [Pi.add_apply,add_sub_add_comm,map_add,w₁ a d j m aj dj,y₁ a d j m aj dj]
    rw [map_add,add_sub_add_comm,w₂ i hi m,y₂ i hi m]
  smul_mem' := by
    rintro b u ⟨v,h⟩
    refine ⟨b • v,fun a d qa ad => ?_,fun a d j qa ad aj dj => ?_,
      fun a d j k aj dj ak dk => ?_,fun i hi j hj ij => ?_,fun f => ?_⟩
    · rw [map_smul,h.tail a d qa ad]
    · rw [Pi.smul_apply,map_smul,h.fixed a d j qa ad aj dj]
    · rw [Pi.smul_apply,Pi.smul_apply,← smul_sub,map_smul,h.overlap a d j k aj dj ak dk]
    · rw [Pi.smul_apply,map_smul,← smul_sub,h.motion i hi j hj ij]
    obtain ⟨w,w₁,w₂⟩ := h.cuts f
    refine ⟨b • w,fun a d j m aj dj => ?_,fun i hi m => ?_⟩
    · rw [Pi.smul_apply,← smul_sub,map_smul,w₁ a d j m aj dj]
    rw [map_smul,← smul_sub,w₂ i hi m]

theorem frames_local : frames B p q ≤ localValues B p q := by
  rintro u ⟨v,h⟩
  simp only [localValues,Submodule.mem_iInf]
  intro j hj
  exact ⟨v j,fun i hi => h.motion i (Finset.mem_erase.mp hi).2 j hj (Finset.mem_erase.mp hi).1⟩

variable {B} {b : cocycles₁ B} {x : S → B} {c : S}

theorem frame_of_pair (w : WindowWitness B b x) {y z : B}
    (step : ∀ i : S, i ≠ p → i ≠ q → transform b (D i) y = z)
    (tail : ∀ a d : S, q < a → a < d → transform b (T a d) y = y ∧ transform b (T a d) z = z) :
    z-y ∈ frames B p q ∧ ∀ i ∈ active p q, B.ρ (D i) y - y = z-y + b (D i) := by
  have motion (i : S) (hi : i ∈ active p q) : B.ρ (D i) y - y = z-y + b (D i) := by
    simp only [active,Finset.mem_erase] at hi
    have e : B.ρ (D i) y - b (D i) = z := step i hi.2.1 hi.1
    rw [← e]
    abel
  have fix (a d j : S) (aj : a ≠ j) (dj : d ≠ j) : transform b (T a d) (x j) = x j := by
    have e : B.ρ (T a d) (x j) - x j = b (T a d) := w.omitMark j a d aj dj
    change B.ρ _ _ - b _ = _
    rw [← e,sub_sub_cancel]
  refine ⟨⟨fun j => y-x j,fun a d qa ad => ?_,fun a d j qa ad aj dj => ?_,
    fun a d j k aj dj ak dk => ?_,fun i hi j hj ij => ?_,fun f => ?_⟩,motion⟩
  · rw [← difference b, (tail a d qa ad).2, (tail a d qa ad).1]
  · rw [← difference b, (tail a d qa ad).1,fix a d j aj dj]
  · rw [sub_sub_sub_cancel_left,← difference b,fix a d k ak dk,fix a d j aj dj]
  · simp only [active,Finset.mem_erase] at hj
    rw [map_sub,sub_sub_sub_comm,motion i hi,solve_step w hj.2.1 hj.1 ij,add_sub_cancel_right]
  obtain ⟨t,ht⟩ := w.localize f
  refine ⟨y-t,fun a d j m aj dj => ?_,fun i hi m => ?_⟩
  · have e : B.ρ (T a d) t - t = b (T a d) := ht ⟨_,m⟩
    have g : B.ρ (T a d) (x j) - x j = b (T a d) := w.omitMark j a d aj dj
    rw [sub_sub_sub_cancel_left,map_sub,sub_eq_iff_eq_add.mp e,sub_eq_iff_eq_add.mp g,
      add_sub_add_left_eq_sub]
  have e : B.ρ (D i) t - t = b (D i) := ht ⟨_,m⟩
  rw [map_sub,sub_sub_sub_comm,motion i hi,e,add_sub_cancel_right]

theorem with_frame [FiniteDimensional ℂ B] (w : WindowWitness B b x)
    (pq : Gap p q) (qc : Gap q c) (first : ∀ a : S, p ≤ a) :
    ∃ u ∈ frames B p q, ∃ y : B, ∀ i ∈ active p q, B.ρ (D i) y - y = u + b (D i) := by
  obtain ⟨y,z,step,tail⟩ := common_pair w pq qc first
  obtain ⟨mem,eq⟩ := frame_of_pair w step tail
  exact ⟨z-y,mem,y,eq⟩

end CatLib.Frobenius.External.Chord.PacketTest
