/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:43:41 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketWordSystem

public import CatLib.FusionCategory.Frobenius.PacketWordDimension

/-! # Finite certificates with explicit bounds on faces and word equations -/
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

variable [FiniteDimensional ℂ B]

private theorem size_of_system (s : FaceList n S) :
    finrank ℂ (B × (↥s → B)) = finrank ℂ B + s.card * finrank ℂ B := by
  rw [finrank_prod]
  congr 1
  simp only [finrank_pi_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_coe,
    smul_eq_mul]

/-- The entire word space can be recovered by finitely many equations.
Each face has its own auxiliary variable, so we first select faces and
only then count equations on their joint system. -/
theorem compress_words (i : S) :
    ∃ (s : FaceList n S) (t : Finset (FaceEntry r s)),
      tested B i s t = wordParameters B i ∧
      s.card + finrank ℂ (wordParameters B i) ≤ finrank ℂ B ∧
      t.card + finrank ℂ (wordParameters B i) ≤ finrank ℂ B + s.card * finrank ℂ B := by
  obtain ⟨s,hs,ds⟩ := select_system (faceParameters B i)
  obtain ⟨t,ht,dt⟩ := select_system (entryKernel B i (s := s))
  have eq : (allEntries B i s).map (LinearMap.fst ℂ B (↥s → B)) = wordParameters B i :=
    (entries_projection B s).trans hs
  refine ⟨s,t,?_,ds,?_⟩
  · unfold tested
    rw [ht]
    exact eq
  have le := Submodule.finrank_map_le (LinearMap.fst ℂ B (↥s → B)) (allEntries B i s)
  rw [eq] at le
  rw [size_of_system B s] at dt
  exact (Nat.add_le_add_left le _).trans dt

def WordCertificate (i : S) : Prop :=
  ∃ (s : FaceList n S) (t : Finset (FaceEntry r s)),
    s.card + finrank ℂ (adjustments B i) ≤ finrank ℂ B ∧
    t.card + finrank ℂ (adjustments B i) ≤ finrank ℂ B + s.card * finrank ℂ B ∧
    tested B i s t ≤ adjustments B i

theorem word_certificate_iff (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (hr : 0 < r) (i : S) :
    WordCertificate B i ↔ JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B := by
  constructor
  · rintro ⟨s,t,_,_,cert⟩
    exact (word_detection_iff B ok size hr i).mpr ((word_le_tested B s t).trans cert)
  intro joint
  obtain ⟨s,t,eq,h,k⟩ := compress_words B i
  rw [(equal_parameters_iff B ok size hr i).mpr joint] at eq h k
  exact ⟨s,t,h,k,eq.le⟩


end CatLib.Frobenius.External.Chord.PacketTest
