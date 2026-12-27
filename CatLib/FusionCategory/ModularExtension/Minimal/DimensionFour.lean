/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.FusionCategory.ModularExtension.Minimal.SlightlyDegenerateDimension
public import CatLib.FusionCategory.Dimension.IntrinsicBasic
public import CatLib.FusionCategory.Signature.Intrinsic

/-! # Minimal extensions of super vector spaces in dimension four -/

@[expose] public section
namespace CatLib.TensorCategory

open CategoryTheory

variable {M : Type*} [Category* M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
    [BraidedCategory M] [AdmitsFusion ℂ M]
    (ι : SVec ℂ ⥤ M) [ι.Braided] [ι.Additive] [ι.Linear ℂ] [ι.Full] [ι.Faithful]

/-- The image of a minimal extension of the symmetric category of super vector spaces
is its own centralizer, and conversely. No choice of duals is needed here. -/
theorem isMinimalExtension_sVec_iff_centralizer_essImage (hM : HasTrivialMugerCenter M) :
    IsMinimalExtension ι ↔ braidedCentralizer ι.essImage = ι.essImage := by
  have hmap : (mugerCenter (SVec ℂ)).map ι = ι.essImage := by
    rw [SVec.mugerCenter_eq_top, ObjectProperty.map_top]
  exact ⟨fun h => (congrArg braidedCentralizer hmap).symm.trans h.centralizer_map_mugerCenter,
    fun h => ⟨‹_›, hM, ‹_›, ‹_›, ‹_›, ‹_›, (congrArg braidedCentralizer hmap).trans h⟩⟩

variable [RightRigidCategory M]

/-- The slightly degenerate dimension criterion specializes to dimension four over
super vector spaces, with the identity as the marked center. -/
theorem isMinimalExtension_sVec_iff_globalDim_eq_four (hM : HasTrivialMugerCenter M) :
    IsMinimalExtension ι ↔ globalDim ℂ M = 4 := by
  have hs : IsSlightlyDegenerate ℂ (SVec ℂ) := ⟨(SuperWitt.sVec ℂ).base⟩
  have hd : 2 * globalDim ℂ (SVec ℂ) = 4 := by
    have h : globalDim ℂ (SVec ℂ) = 2 :=
      (FusionCategory.intrinsicDim_eq ℂ (SVec ℂ) _).trans Signature.svec
    rw [h]
    norm_num
  rw [(isMinimalExtension_iff_of_isSlightlyDegenerate hs ι hM).1, ← hd]
  exact ⟨fun h => h.globalDim_eq, fun h => ⟨hs, hM, ‹_›, ‹_›, ‹_›, ‹_›, h⟩⟩

/-- The centralizer of the embedded super vector spaces is exactly the image if and
only if the target has global dimension four. -/
theorem centralizer_essImage_eq_iff_globalDim_eq_four (hM : HasTrivialMugerCenter M) :
    braidedCentralizer ι.essImage = ι.essImage ↔ globalDim ℂ M = 4 :=
  (isMinimalExtension_sVec_iff_centralizer_essImage ι hM).symm.trans
    (isMinimalExtension_sVec_iff_globalDim_eq_four ι hM)

end CatLib.TensorCategory
