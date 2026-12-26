/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.SlightlyDegenerate.Laws
public import CatLib.FusionCategory.ModularExtension.ChargedTruncation.CentreTruncation
public import CatLib.FusionCategory.ModularExtension.ChargedTruncation.Coherence
public import CatLib.FusionCategory.ModularExtension.ChargedTruncation.Extension
public import CatLib.FusionCategory.ModularExtension.ChargedTruncation.Nonvanishing
public import CatLib.FusionCategory.ModularExtension.ChargedTruncation.SelfDual

@[expose] public section
attribute [local instance] CatLib.FusionCenter.centerRigid
open CatLib
/-! # Minimal non-degenerate extensions: proofs -/

universe v u w

namespace CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory

/-- **Existence of minimal non-degenerate extensions** (Johnson-Freyd–Reutter, main theorem).

Route: the paper identifies the centre of the fusion 2-category suspending `C` with that of the one
suspending `sVec`, by a count of components, an S-matrix and an invariant of the Klein bottle. In
its introduction it sketches another proof, in which the extension is `C` and a charged component,
by the theorem of Davydov and Nikshych on extensions by `ℤ/2` and the same results. Departure: none
of them is used, but the extension has the shape of the second proof. The Drinfeld centre of `C` has
a self-dual simple object with double braiding `-1` with the transparent fermion; its component over
the image `D` of `C`, written `X`, gives a category `D ⊕ X` in which two objects of `X` multiply to
the part in `D` of their product. The associator and the braiding are those of the centre, rescaled
on three and on two objects of `X` by numbers `λ`, `μ`: the projectors on three objects of `X`
satisfy the relations `p₁₂ p₂₃ p₁₂ = τ p₁₂` and their braided forms with a number `k`, so the
pentagon and the hexagons hold for `λ² τ = 1` and `μ² = λ k`. These steps are
`CatLib.FusionCategory.ModularExtension.exists_selfDual_charged`, `CatLib.FusionCategory.ModularExtension.exists_isCharged_drinfeldCenter`, the
coherence `CatLib.FusionCategory.ModularExtension.Truncation.IsCharged.exists_isCoherent` of charged data, and
`CatLib.FusionCategory.ModularExtension.exists_extension_of_isCharged`. -/
theorem _root_.CatLib.IsSlightlyDegenerate.exists_minimal_extension {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] [AdmitsFusion ℂ C] (hC : IsSlightlyDegenerate ℂ C) :
    ∃ (M : Type u) (_ : Category.{v} M) (_ : Preadditive M) (_ : Linear ℂ M)
      (_ : MonoidalCategory M) (_ : BraidedCategory M) (_ : RightRigidCategory M)
      (_ : AdmitsFusion ℂ M) (ι : C ⥤ M) (_ : ι.Braided),
      HasTrivialMugerCenter M ∧ IsFaithfulExactLinear ℂ ι ∧ ι.Full ∧
        IsMinimalExtension ι ∧ IsFusionSubcategory ℂ ι.essImage ∧
        braidedCentralizer ι.essImage = (mugerCenter C).map ι ∧
        IsBraidedEquivalent ℂ (braidedCentralizer ι.essImage).FullSubcategory (SuperVec ℂ).1 ∧
        globalDim ℂ M = 2 * globalDim ℂ C := by
  have := AdmitsMultitensor.monoidalPreadditive (k := ℂ) (C := C)
  have := AdmitsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have : AdmitsFusion ℂ (Center C) := Center.isFusion_of_isFusion_of_charZero ℂ
  obtain ⟨r⟩ := AdmitsMultitensor.hasDuals (k := ℂ) (C := Center C)
  have := AdmitsMultitensor.monoidalPreadditive (k := ℂ) (C := Center C)
  have := AdmitsMultitensor.monoidalLinear (k := ℂ) (C := Center C)
  let F := Center.ofBraided C
  have : F.Full := Center.full_ofBraided
  have : F.Faithful := Center.faithful_ofBraided
  have : F.Additive := Center.additive_ofBraided
  have : F.Linear ℂ := Center.linear_ofBraided ℂ
  obtain ⟨f, w, hf, hfs, hβ, hff, hcl, hws, hm, hd⟩ := CatLib.FusionCategory.ModularExtension.exists_selfDual_charged hC
  obtain ⟨T, hT, hD⟩ := CatLib.FusionCategory.ModularExtension.exists_isCharged_drinfeldCenter hf hβ hff hcl hm hd
  obtain ⟨τ, k, hτ, hk, hcoh⟩ := hT.exists_isCoherent hT.exists_p₁₂_p₂₃_p₁₂_ne_zero
  exact CatLib.FusionCategory.ModularExtension.exists_extension_of_isCharged F hC hff hcl hT hD hcoh hτ hk

end CatLib.TensorCategory
