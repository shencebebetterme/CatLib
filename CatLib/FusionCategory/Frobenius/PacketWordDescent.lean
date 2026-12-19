/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:40:18 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketWordRows

public import CatLib.FusionCategory.Frobenius.PacketWordCharts

/-! # Descent of word equations to normalized cocycles -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {n r : ℕ} {S : Finset ℕ}
    {i : S} (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "T" => bothEnds (S := S) n r
open Defect
local notation "G" => orderedMoving (n := n) r 1 S
local notation "O" => away (S := S) n r i
local notation "F" => incident (S := S) n r i

variable {B}

theorem relation_realization {v : B} (hv : v ∈ faceParameters B i (none : WordFace n S)) :
    ∃ b : cocycles₁ B, ∀ w : ChordWord S, periodMap B i w v = b (endpoint n r w) := by
  choose rep hrep using fun g : G => read_word g
  let b (g : G) := periodMap B i (rep g) v
  have agrees (w : ChordWord S) : periodMap B i w v = b (endpoint n r w) :=
    period_congr hv (hrep _).symm
  refine ⟨⟨b,(mem_cocycles₁_iff b).mpr ?_⟩,agrees⟩
  intro g h
  have e := agrees (rep g ++ rep h)
  rw [endpoint_append,period_append,hrep,hrep] at e
  exact e.symm

theorem word_realization {v : B} (hv : v ∈ wordParameters B i) :
    ∃ b : cocycles₁ B, ∀ w : ChordWord S, periodMap B i w v = b (endpoint n r w) := by
  exact relation_realization ((iInf_le (faceParameters B i) none) hv)

def readCocycle (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)) (i : S) :
    wordParameters B i →ₗ[ℂ] cocycles₁ B where
  toFun v := (word_realization v.property).choose
  map_add' v u := by
    apply Subtype.ext
    funext g
    obtain ⟨w,rfl⟩ := read_word g
    exact ((word_realization (v+u).property).choose_spec w).symm.trans
      ((map_add (periodMap B i w) v.val u.val).trans
        (congrArg₂ (· + ·) ((word_realization v.property).choose_spec w)
          ((word_realization u.property).choose_spec w)))
  map_smul' a v := by
    apply Subtype.ext
    funext g
    obtain ⟨w,rfl⟩ := read_word g
    exact ((word_realization (a • v).property).choose_spec w).symm.trans
      ((map_smul (periodMap B i w) a v.val).trans
        (congrArg (a • ·) ((word_realization v.property).choose_spec w)))

theorem read_period (v : wordParameters B i) (w : ChordWord S) :
    periodMap B i w v.val = readCocycle B i v (endpoint n r w) :=
  (word_realization v.property).choose_spec w

theorem read_local (v : wordParameters B i) : Local B (readCocycle B i v) := by
  intro f
  obtain ⟨y,hy⟩ := (word_parameters_iff B).mp v.property (some f)
  refine ⟨y,fun g => ?_⟩
  obtain ⟨w,hw⟩ := read_word g.val
  have e := (hy w (by rw [hw]; exact g.property)).symm.trans (read_period v w)
  rw [hw] at e
  exact e

theorem write_period {b : cocycles₁ B} {v : B}
    (a : O ≤ fixesNegative b v) (d : F ≤ fixesNegative b 0) (loc : Local B b) :
    ∃ u : wordParameters B i, u.val = v ∧ readCocycle B i u = b := by
  have mem : v ∈ wordParameters B i := by
    rw [word_parameters_iff]
    rintro (_|f)
    · refine ⟨0,fun w hw => ?_⟩
      have h : endpoint n r w = 1 := hw
      rw [period_eq a d,h]
      simp
    obtain ⟨z,hz⟩ := loc f
    exact ⟨z,fun w hw => (period_eq a d w).trans (hz ⟨_,hw⟩).symm⟩
  let u : wordParameters B i := ⟨v,mem⟩
  refine ⟨u,rfl,Subtype.ext (funext fun g => ?_)⟩
  obtain ⟨w,rfl⟩ := read_word g
  exact (read_period u w).symm.trans (period_eq a d w)


end CatLib.Frobenius.External.Chord.PacketTest
