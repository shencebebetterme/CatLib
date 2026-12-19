/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:42:28 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketSelect

/-! # Combining the selected faces in one linear system -/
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

abbrev FaceList (n : ℕ) (S : Finset ℕ) := Finset (WordFace n S)

abbrev FaceEntry (r : ℕ) (s : FaceList n S) := Σ f : ↥s, FaceWords r f.val

/-- First variable global, one more variable per face. -/
def entryKernel (i : S) {s : FaceList n S} (a : FaceEntry r s) :
    Submodule ℂ (B × (↥s → B)) :=
  LinearMap.ker ((wordRow B i a.2.val).comp
    ((LinearMap.fst ℂ B (↥s → B)).prod
      ((LinearMap.proj a.1).comp (LinearMap.snd ℂ B (↥s → B)))))

def allEntries (i : S) (s : FaceList n S) :=
  ⨅ a : FaceEntry r s, entryKernel B i a

def tested (i : S) (s : FaceList n S) (t : Finset (FaceEntry r s)) : Submodule ℂ B :=
  (⨅ a ∈ t, entryKernel B i a).map (LinearMap.fst ℂ B (↥s → B))

theorem entries_iff {s : FaceList n S} {v : B} {y : ↥s → B} :
    (v,y) ∈ allEntries B i s ↔ ∀ f : ↥s, (v,y f) ∈ faceEquations B i f.val := by
  simp only [allEntries,faceEquations,Submodule.mem_iInf]
  exact ⟨fun h f w => h ⟨f,w⟩,fun h a => h a.1 a.2⟩

theorem entries_projection (s : FaceList n S) :
    (allEntries B i s).map (LinearMap.fst ℂ B (↥s → B)) =
      ⨅ f ∈ s, faceParameters B i f := by
  ext v
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨⟨u,y⟩,h,e⟩
    change u = v at e
    subst u
    simp only [Submodule.mem_iInf]
    exact fun f hf => ⟨(v,y ⟨f,hf⟩),(entries_iff B).mp h ⟨f,hf⟩,rfl⟩
  intro h
  simp only [Submodule.mem_iInf] at h
  have one (f : ↥s) : ∃ y : B, (v,y) ∈ faceEquations B i f.val := by
    have a := h f.val f.property
    rw [faceParameters,Submodule.mem_map] at a
    obtain ⟨⟨u,y⟩,hu,e⟩ := a
    change u = v at e
    exact ⟨y,e ▸ hu⟩
  choose y hy using one
  exact ⟨(v,y),(entries_iff B).mpr hy,rfl⟩

theorem word_le_tested (s : FaceList n S) (t : Finset (FaceEntry r s)) :
    wordParameters B i ≤ tested B i s t := by
  have h : wordParameters B i ≤ ⨅ f ∈ s, faceParameters B i f :=
    le_iInf fun f => le_iInf fun _ => iInf_le _ f
  rw [← entries_projection] at h
  exact h.trans (Submodule.map_mono
    (le_iInf fun a => le_iInf fun _ => iInf_le (entryKernel B i) a))


end CatLib.Frobenius.External.Chord.PacketTest
