/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:38:53 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketWord

/-! # Linear equations on words landing on a face -/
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

/-- The extra index records the relations of the moving group. -/
abbrev WordFace (n : ℕ) (S : Finset ℕ) := Option (OrderedFace n S)

def wordSubgroup (r : ℕ) : WordFace n S → Subgroup (orderedMoving (n := n) r 1 S)
  | none => ⊥
  | some f => f.cut r

abbrev FaceWords (r : ℕ) (f : WordFace n S) :=
  {w : ChordWord S // endpoint n r w ∈ wordSubgroup r f}

def wordRow (i : S) (w : ChordWord S) : (B × B) →ₗ[ℂ] B :=
  (periodMap B i w).comp (LinearMap.fst ℂ B B) -
    (B.ρ (endpoint n r w) - 1).comp (LinearMap.snd ℂ B B)

theorem row_iff {w : ChordWord S} (v y : B) :
    (v,y) ∈ LinearMap.ker (wordRow B i w) ↔
      periodMap B i w v = B.ρ (endpoint n r w) y - y :=
  sub_eq_zero

def faceEquations (i : S) (f : WordFace n S) : Submodule ℂ (B × B) :=
  ⨅ w : FaceWords r f, LinearMap.ker (wordRow B i w.val)

def faceParameters (i : S) (f : WordFace n S) : Submodule ℂ B :=
  (faceEquations B i f).map (LinearMap.fst ℂ B B)

def wordParameters (i : S) : Submodule ℂ B :=
  ⨅ f : WordFace n S, faceParameters B i f

theorem face_parameters_iff (f : WordFace n S) {v : B} :
    v ∈ faceParameters B i f ↔ ∃ y : B,
      ∀ w : ChordWord S, endpoint n r w ∈ wordSubgroup r f →
        periodMap B i w v = B.ρ (endpoint n r w) y - y := by
  rw [faceParameters,Submodule.mem_map]
  constructor
  · rintro ⟨⟨x,y⟩,mem,e⟩
    change x = v at e
    subst x
    rw [faceEquations,Submodule.mem_iInf] at mem
    exact ⟨y,fun w hw => (row_iff B v y).mp (mem ⟨w,hw⟩)⟩
  rintro ⟨y,h⟩
  refine ⟨(v,y),?_,rfl⟩
  rw [faceEquations,Submodule.mem_iInf]
  exact fun w => (row_iff B v y).mpr (h w.val w.property)

theorem word_parameters_iff {v : B} :
    v ∈ wordParameters B i ↔ ∀ f : WordFace n S, ∃ y : B,
      ∀ w : ChordWord S, endpoint n r w ∈ wordSubgroup r f →
        periodMap B i w v = B.ρ (endpoint n r w) y - y := by
  rw [wordParameters,Submodule.mem_iInf]
  exact forall_congr' fun f => face_parameters_iff B f

variable {B} {v : B} (hv : v ∈ faceParameters B i (none : WordFace n S))

include hv in
theorem period_relation {w : ChordWord S} (e : endpoint n r w = 1) :
    periodMap B i w v = 0 := by
  obtain ⟨y,hy⟩ := (face_parameters_iff B none).mp hv
  rw [hy w (by rw [e]; exact Subgroup.one_mem _),e,map_one,End.one_apply,sub_self]

include hv in
theorem period_congr {u w : ChordWord S} (e : endpoint n r u = endpoint n r w) :
    periodMap B i u v = periodMap B i w v := by
  obtain ⟨t,ht⟩ := read_word (endpoint n r w)⁻¹
  have p := period_relation hv (w := u ++ t) (by rw [endpoint_append,e,ht,mul_inv_cancel])
  have q := period_relation hv (w := w ++ t) (by rw [endpoint_append,ht,mul_inv_cancel])
  rw [period_append,e] at p
  rw [period_append] at q
  exact add_left_cancel (p.trans q.symm)


end CatLib.Frobenius.External.Chord.PacketTest
