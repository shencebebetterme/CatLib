/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 12:33:08 +08:00
-/
import CatLib.FusionCategory.ModularExtension.Minimal.DimensionFour
import CatLib.FusionCategory.ModularExtension.Minimal.UnitaryClasses
import CatLib.FusionCategory.ModularExtension.Minimal.Kinds

/-! Dimension and marked classes of minimal extensions of super vector spaces. -/

open CategoryTheory CatLib CatLib.TensorCategory

example {M : Type*} [Category* M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
    [BraidedCategory M] [RightRigidCategory M] [AdmitsFusion ℂ M]
    (ι : SVec ℂ ⥤ M) [ι.Braided] [ι.Additive] [ι.Linear ℂ] [ι.Full] [ι.Faithful]
    (nd : HasTrivialMugerCenter M) :
    (IsMinimalExtension ι ↔ braidedCentralizer ι.essImage = ι.essImage) ∧
      (IsMinimalExtension ι ↔ TensorCategory.globalDim ℂ M = 4) :=
  ⟨isMinimalExtension_sVec_iff_centralizer_essImage ι nd,
    isMinimalExtension_sVec_iff_globalDim_eq_four ι nd⟩

example : ∃ u : Mext (SVec ℂ) ≃ MinimalMext (SVec ℂ),
    ∀ (U : ModularExtension (SVec ℂ)) (E : MinimalExtension (SVec ℂ)),
      u (Quotient.mk _ U) = Quotient.mk _ E ↔ LinearBraidedEquivalence.Over ℂ U.ι E.ι :=
  ⟨Mext.equivMinimalSVec, Mext.equivMinimalSVec_apply_eq_iff⟩

example : Nat.card (Mext (SVec ℂ)) = 16 := by
  rw [Nat.card_congr Mext.equivMinimalSVec, MinimalExtension.card_minimalMext_sVec]

open CatLib.TensorCategory.MinimalExtension
open CatLib.TensorCategory.Sixteen
variable (ζ : {z : ℂ // z ^ 8 = -1}) (κ : {z : ℂ // z ^ 8 = 1})
    (E F : MinimalExtension (SVec ℂ))

example (h : E.cls = kindEquiv (.inl ζ)) :
    ∃ ξ : ℂ, ξ ^ 8 = -1 ∧ IsIsingType ξ E.ι ∧
      isingR ξ none none (some 1) = ζ ∧ isingR ξ none none isingFermion = (ζ : ℂ) ^ (-3 : ℤ) :=
  ⟨isingParameter ζ, (isingParameter ζ).2, (mk_eq_kindEquiv_inl_iff ζ E).mp h, isingR_channels ζ⟩

example (h : (κ : ℂ) ^ 4 = -1) :
    E.cls = kindEquiv (.inr κ) ↔ IsCyclicType κ E.ι := by
  rw [mk_eq_kindEquiv_inr_iff, h]
  norm_num

example (h : (κ : ℂ) ^ 4 = 1) :
    E.cls = kindEquiv (.inr κ) ↔ IsKleinType κ E.ι := by
  rw [mk_eq_kindEquiv_inr_iff, h]
  norm_num

example (h : IsIsingType (isingParameter ζ) E.ι) (hκ : (κ : ℂ) ^ 4 = 1)
    (p : IsKleinType κ F.ι) :
    ¬ LinearBraidedEquivalence.Over ℂ E.ι F.ι := by
  intro e
  have eq : E.cls = F.cls := MinimalMext.mk_eq_iff.mpr e
  rw [(mk_eq_kindEquiv_inl_iff ζ E).mpr h,
    (mk_eq_kindEquiv_inr_iff κ F).mpr (.inr ⟨hκ,p⟩)] at eq
  cases kindEquiv.injective eq

example : Nat.card {ζ : ℂ // ζ ^ 8 = -1} = 8 ∧ Nat.card {κ : ℂ // κ ^ 8 = 1} = 8 :=
  card_kinds
