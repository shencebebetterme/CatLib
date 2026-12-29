/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 22:32:38 +08:00
-/
module

public import CatLib.FusionCategory.Codegree.CharacterRank
public import CatLib.FusionRing.CompleteCharacters
public import CatLib.TensorCategory.ProjectiveActions
public import CatLib.FusionRing.CharacterCompleteness

/-! # A complete family of complex characters in the braided case -/

@[expose] public section
noncomputable section
namespace CatLib.Codegree
open CategoryTheory MonoidalCategory FusionCenter InducedUnit CharacterProjector Codegree
open scoped Classical ComplexConjugate IntermediateField
open IntermediateField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
theorem rows_of_commute {C : Type*} [Category* C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)]
    (comm : ∀ x y : GrothendieckRing C, Commute x y) :
    ∃ χ : SimpleClass C → GrothendieckRing C →+* ℂ, Function.Bijective χ := by
  let E := (fusionCategorification (C := C) ℂ).ringEquiv
  let : CommRing (fusionMatrixAlgebra (C := C) ℂ) := {
    (inferInstance : Ring (fusionMatrixAlgebra (C := C) ℂ)) with
    mul_comm := fun a b => E.injective (by rw [map_mul,map_mul];exact (comm _ _).eq) }
  obtain ⟨χ,h⟩ := (fusionBasedRingData (C := C) ℂ).exists_complex_characters
  let ρ (i : SimpleClass C) := (χ i).comp E.symm.toRingHom
  have inj : Function.Injective ρ := by
    intro i j eq
    apply h
    apply RingHom.ext
    intro x
    simpa [ρ] using DFunLike.congr_fun eq (E x)
  exact ⟨ρ,inj,characters_exhaustive (simpleBasis (C := C) ℂ) ρ inj rfl⟩

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C

omit [Fintype (SimpleClass C)] in
theorem braided_commute (x y : GrothendieckRing C) : Commute x y := by
  induction x using GrothendieckRing.induction_on with
  | neg_one => simp [Commute]
  | add _ _ ha hb => exact ha.add_left hb
  | mul _ _ ha hb => exact ha.mul_left hb
  | of X =>
    induction y using GrothendieckRing.induction_on with
    | neg_one => simp [Commute]
    | add _ _ ha hb => exact ha.add_right hb
    | mul _ _ ha hb => exact ha.mul_right hb
    | of Y =>
      change GrothendieckRing.of X * GrothendieckRing.of Y = GrothendieckRing.of Y * GrothendieckRing.of X
      rw [← GrothendieckRing.of_tensor,← GrothendieckRing.of_tensor]
      exact GrothendieckRing.of_iso (β_ X Y)

/-- A braiding ensures that the formal codegrees of one-dimensional
characters alone account for the whole rank. -/
theorem braided_rows :
    ∃ χ : L → GrothendieckRing C →+* ℂ, Function.Bijective χ := by
  exact rows_of_commute braided_commute

end CatLib.Codegree
