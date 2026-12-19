/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:50:07 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketFaceKey
public import CatLib.FusionCategory.Frobenius.PacketUniformWords

/-! # Uniform finite tests on the full ordered group -/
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

theorem face_transport (full : orderedMoving (n := n) r 1 S = ⊤)
    {f h : OrderedFace n S} (key : faceKey h = faceKey f)
    {v : B} (rel : v ∈ faceParameters B i none)
    (mem : v ∈ faceParameters B i (some h)) : v ∈ faceParameters B i (some f) := by
  obtain ⟨b,e⟩ := relation_realization rel
  obtain ⟨g,hg⟩ := cut_conjugate full key
  obtain ⟨y,hy⟩ := (face_parameters_iff B _).mp mem
  have fix (x : G) (hx : x ∈ h.cut r) : transform b x y = y := by
    obtain ⟨w,rfl⟩ := read_word x
    change B.ρ _ y - b _ = y
    rw [← e,hy w hx,sub_sub_cancel]
  refine (face_parameters_iff B _).mpr ⟨transform b g⁻¹ y, fun w hw => ?_⟩
  have move := fix _ (hg _ hw)
  rw [map_mul,map_mul,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply] at move
  have back : transform b g (transform b g⁻¹ y) = y := by
    rw [← Equiv.Perm.mul_apply,← map_mul,mul_inv_cancel,map_one]; rfl
  have fixed := (transform b g).injective (move.trans back.symm)
  rw [e]
  let z := transform b g⁻¹ y
  change B.ρ (endpoint n r w) z - b (endpoint n r w) = z at fixed
  rw [sub_eq_iff_eq_add] at fixed
  change b (endpoint n r w) = B.ρ (endpoint n r w) z - z
  rw [fixed,add_sub_cancel_left]

theorem uniform_full_words (r d : ℕ) (full : orderedMoving (n := n) r 1 S = ⊤) :
    ∃ (s : FaceList n S) (t : Finset (FaceEntry r s)),
      ∀ (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)) [FiniteDimensional ℂ B],
        finrank ℂ B = d → ∀ i : S, tested B i s t = wordParameters B i := by
  obtain ⟨reps,cover⟩ := finite_keys n S
  let s : FaceList n S := insert none (reps.image some)
  obtain ⟨t,test⟩ := uniform_lists r d s
  refine ⟨s,t,fun B _ dim i => le_antisymm ?_ (word_le_tested B s t)⟩
  rw [test B dim i]
  intro v hv
  simp only [Submodule.mem_iInf] at hv
  have rel := hv none (Finset.mem_insert_self _ _)
  rw [wordParameters,Submodule.mem_iInf]
  rintro (_|f)
  · exact rel
  obtain ⟨h,hh,key⟩ := cover f
  exact face_transport B full key rel
    (hv _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hh)))

theorem uniform_full_detection (d : ℕ) (ok : S ⊆ Finset.Icc 1 n)
    (size : 5 ≤ S.card) (hr : 0 < r) (full : orderedMoving (n := n) r 1 S = ⊤) :
    ∃ (s : FaceList n S) (t : Finset (FaceEntry r s)),
      ∀ (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)) [FiniteDimensional ℂ B],
        finrank ℂ B = d → ∀ i : S,
        JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B ↔
          ∃ P : (↥t → B) →ₗ[ℂ] B ⧸ adjustments B i,
            P.comp (readings B i t) = (adjustments B i).mkQ ∧ P.comp (changes B t) = 0 := by
  obtain ⟨s,t,test⟩ := uniform_full_words r d full
  refine ⟨s,t,fun B _ dim i => ?_⟩
  rw [← elimination_iff,test B dim i,word_detection_iff B ok size hr i]


end CatLib.Frobenius.External.Chord.PacketTest
