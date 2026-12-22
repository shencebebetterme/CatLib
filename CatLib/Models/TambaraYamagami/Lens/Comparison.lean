/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 19:35:48 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.Center.SurgeryData
public import CatLib.Models.TambaraYamagami.Lens.Equivalence
public import CatLib.FusionCategory.LensSpace.StateSum

/-! # From the skeleton state sum to the lens surgery formula -/

@[expose] public section
noncomputable section
namespace CatLib.TambaraYamagami.Lens
open CategoryTheory Bicharacter FusionCenter
open scoped Classical
attribute [local instance] centerRigid FusionCategory.center
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
variable {A : Type} [AddCommGroup A] [LinearOrder A] [Fintype A]
    (χ : A → A → ℂˣ) (τ : ℂ) [IsParameterPair χ τ]
local notation "TY" => Category χ τ
local notation "Z" => Center (Category χ τ)
local instance : BraidedFusionCategory ℂ Z := BraidedFusionCategory.ofExisting ℂ _
local instance : Fintype (SimpleClass (TY)) := SimpleClass.fintype ℂ _
local instance : Fintype (SimpleClass (Z)) := SimpleClass.fintype ℂ _

theorem positive_pivot :
    ∃ p : PivotalStructure TY, p.IsSpherical ∧
      ∀ i : SimpleClass (TY), pivotalDimension ℂ p i.rep = (fusionFPDim ℂ i.rep : ℂ) := by
  have w : IsWeaklyIntegralFusion (C := TY) ℂ := by
    refine ⟨2 * (Fintype.card A : ℤ),?_⟩
    rw [globalFPDim]
    push_cast
    rfl
  obtain ⟨p,hs,h⟩ := IntrinsicSphericalization.positive_spherical_of_pseudoUnitary
    (IntrinsicSphericalization.pseudoUnitary_of_weaklyIntegral w)
  exact ⟨p,hs,p.dimension_eq_fpDim_of_positive h⟩

/-- The surgery presentation is a consequence of the state sum.
The positive pivot is arbitrary. -/
def presentationOfPivot (p : PivotalStructure TY) (hs : p.IsSpherical)
    (hd : ∀ i : SimpleClass (TY), pivotalDimension ℂ p i.rep = (fusionFPDim ℂ i.rep : ℂ)) :
    Presentation χ τ id (LensSpace.stateSum p) (SimpleClass (Z)) := by
  let r := ribbonCenterOfSpherical ℂ p hs
  have ht : CenterTwistInducedBy p r.toBraidingTwist := centerBraidingTwist_induced p
  have hr : PositiveRibbon r := by
    intro i
    rw [← ribbonTrace_id_eq_ribbonSimpleDimension,centerDimension_eq_pivotalDimension p r ht,
      ← fpDim_center_underlying,pivotalDimension_sum_simples,fusionFPDim_sum_simples,Complex.ofReal_sum]
    simp only [hd,Complex.ofReal_mul,Complex.ofReal_natCast]
  have vol : LensSpace.volume p = 2 * (Fintype.card A : ℂ) := by
    have e := fusionGlobalFPDim_numbering ℂ (Equiv.refl (SimpleClass (TY)))
    rw [globalFPDim] at e
    simp only [LensSpace.volume,hd,← Complex.ofReal_pow,← Complex.ofReal_sum]
    simpa using congrArg Complex.ofReal e.symm
  refine ⟨_,_,Double.surgeryData hr,fun j => ?_⟩
  change LensSpace.stateSum p j = _
  rw [LensSpace.surgery p r hs ht,vol,LensSpace.numerator]
  simp only [ribbonTrace_id_eq_ribbonSimpleDimension]

/-- The invariant is defined by the skeletal contractions alone. -/
def skeletal : ℕ → ℂ := LensSpace.stateSum (positive_pivot χ τ).choose

def presentation : Presentation χ τ id (skeletal χ τ) (SimpleClass (Z)) :=
  presentationOfPivot χ τ _ (positive_pivot χ τ).choose_spec.1 (positive_pivot χ τ).choose_spec.2

theorem skeletal_eq (j : ℕ) : skeletal χ τ j = value χ τ j :=
  (presentation χ τ).formula j

end CatLib.TambaraYamagami.Lens
