/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:46:35 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketRowPolynomial

/-! # Uniform finite word tests at a fixed dimension -/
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

/-- A single finite word list works on the given face for every
representation of dimension d. Neither the basis nor the representation
occurs in the choice of the list. -/
theorem uniform_face (r d : ℕ) (f : WordFace n S) :
    ∃ t : Finset (FaceWords r f), ∀ (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
      [FiniteDimensional ℂ B], finrank ℂ B = d → ∀ i : S,
      (⨅ w ∈ t, LinearMap.ker (wordRow B i w.val)) = faceEquations B i f := by
  obtain ⟨t,test⟩ := select_polynomials (fun w : FaceWords r f => rowPolynomial d w.val)
  refine ⟨t,?_⟩
  intro B _ dim i
  let e : Basis (Fin d) ℂ B := dim ▸ finBasis ℂ B
  apply le_antisymm
  · rintro ⟨v,y⟩ h
    let eval := MvPolynomial.aeval (R := ℂ) (assignment B i e v y)
    have van (w : FaceWords r f) (hw : w ∈ t) (j : Fin d) :
        eval.toRingHom (rowPolynomial d w.val j) = 0 := by
      have hit : wordRow B i w.val (v,y) = 0 := by
        simp only [Submodule.mem_iInf,LinearMap.mem_ker] at h
        exact h w hw
      exact (specialize_row B e v y w.val j (i := i)).trans (by rw [hit,map_zero])
    have all := test eval.toRingHom van
    simp only [faceEquations,Submodule.mem_iInf,LinearMap.mem_ker]
    intro w
    apply e.repr.injective
    ext j
    rw [map_zero,Finsupp.zero_apply]
    exact (specialize_row B e v y w.val j (i := i)).symm.trans (all w j)
  exact le_iInf fun w => le_iInf fun _ => iInf_le _ w

/-- The finite lists for a fixed collection of faces may be chosen once,
simultaneously in the representation and the distinguished mark. -/
theorem uniform_lists (r d : ℕ) (s : FaceList n S) :
    ∃ t : Finset (FaceEntry r s), ∀ (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
      [FiniteDimensional ℂ B], finrank ℂ B = d → ∀ i : S,
      tested B i s t = ⨅ f ∈ s, faceParameters B i f := by
  choose u hu using fun f : ↥s => uniform_face r d f.val
  let t : Finset (FaceEntry r s) := Finset.univ.sigma u
  refine ⟨t,?_⟩
  intro B _ dim i
  rw [← entries_projection,tested]
  apply congrArg (Submodule.map (LinearMap.fst ℂ B (↥s → B)))
  apply le_antisymm
  · rintro ⟨v,y⟩ h
    apply (entries_iff B).mpr
    intro f
    rw [← hu f B dim i,Submodule.mem_iInf]
    intro w
    rw [Submodule.mem_iInf]
    intro hw
    have m : (⟨f,w⟩ : FaceEntry r s) ∈ t := Finset.mem_sigma.mpr ⟨Finset.mem_univ f,hw⟩
    simp only [Submodule.mem_iInf] at h
    exact h _ m
  exact le_iInf fun a => le_iInf fun _ => iInf_le _ a


end CatLib.Frobenius.External.Chord.PacketTest
