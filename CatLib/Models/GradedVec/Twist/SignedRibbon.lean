/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:22:17 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.PointedRibbon
public import CatLib.Models.GradedVec.CharacterAutomorphism
public import CatLib.TensorCategory.Ribbon.ParameterizedData
import CatLib.Modular.MugerCriterion

/-! # Changing the dimensions of pointed ribbon models

A character of exponent two rescales the canonical twist without changing
the braiding. It realizes every allowed sign character on the dimensions
and acts by diagonal congruence on the Hopf-link matrix.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false

namespace GradedVec
open scoped CatLib.GradedVec.Convolution
universe u
variable {k G : Type u} [Field k] [Group G]

/-- The restriction of the character action to a line is the expected scalar. -/
theorem characterMap_line (χ : G →* kˣ) (a : G) :
    characterMap χ (line k a) = (χ a : k) • 𝟙 (line k a) := by
  apply ObjectProperty.hom_ext (IsFinite k G)
  apply NatTrans.ext
  funext ⟨b⟩
  apply ModuleCat.hom_ext
  ext x
  change (χ b : k) • x = (χ a : k) • x
  by_cases h : a = b
  · subst b
    rfl
  · exact @Subsingleton.elim _ (line_off k h) _ _

theorem characterAut_involutive (χ : G →* kˣ) (hχ : ∀ a, χ a ^ 2 = 1) :
    (characterAut χ).val.asIso.hom = (characterAut χ).val.asIso.inv := by
  have h : χ⁻¹ = χ := by
    apply MonoidHom.ext
    intro g
    exact inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using hχ g)
  apply NatTrans.ext
  funext X
  change characterMap χ X = characterMap χ⁻¹ X
  rw [h]

theorem characterMap_unit (χ : G →* kˣ) :
    characterMap χ (𝟙_ (GradedVec k G)) = 𝟙 _ := by
  have h := (show (characterAut χ).val.asIso.hom.IsMonoidal from (characterAut χ).property).unit
  change 𝟙 _ ≫ characterMap χ (𝟙_ (GradedVec k G)) = 𝟙 _ at h
  exact (Category.id_comp _).symm.trans h

end GradedVec

namespace AbelianThreeCocycle.RibbonModel

variable {G : Type} [CommGroup G] [Fintype G] (v : cocycles G ℂˣ)
    (χ : G →* ℂˣ) (hχ : ∀ a, χ a ^ 2 = 1)

open scoped GradedVec.Convolution

/-- The untwisted character action respects the twisted tensor product. -/
theorem signedAut_monoidal :
    (show 𝟭 (RibbonModel v) ⟶ 𝟭 (RibbonModel v) from
      (GradedVec.characterAut χ).val.asIso.hom).IsMonoidal := by
  constructor
  · change 𝟙 _ ≫ GradedVec.characterMap χ (𝟙_ (GradedVec ℂ G)) = 𝟙 _
    rw [Category.id_comp, GradedVec.characterMap_unit]
  · intro X Y
    change 𝟙 _ ≫ GradedVec.characterMap χ ((X : GradedVec ℂ G) ⊗ Y) =
      (GradedVec.characterMap χ X ⊗ₘ GradedVec.characterMap χ Y) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id, GradedVec.characterMap_tensor]

/-- Degreewise multiplication by the sign character. The tensor product
is unchanged by the 3-cocycle, so the same character remains monoidal. -/
def signedAut (hχ : ∀ a, χ a ^ 2 = 1) : ↥(RibbonStructure.involutiveTensorAut (RibbonModel v)) :=
  ⟨(GradedVec.characterAut χ).val, signedAut_monoidal v χ,
    GradedVec.characterAut_involutive χ hχ⟩

/-- The ribbon structure with dimension character `χ`. -/
def signedRibbon : RibbonStructure (RibbonModel v) :=
  (ribbon v).parameterize (signedAut v χ hχ)

theorem signedAut_line (a : G) :
    (signedAut v χ hχ).val.asIso.hom.app (line v a) = (χ a : ℂ) • 𝟙 (line v a) :=
  GradedVec.characterMap_line χ a

theorem signedAut_rep (a : G) :
    (signedAut v χ hχ).val.asIso.hom.app (labels v a).rep =
      (χ a : ℂ) • 𝟙 (labels v a).rep := by
  let e : (labels v a).rep ≅ line v a := SimpleClass.repOfIso (line v a)
  let s := (signedAut v χ hχ).val.asIso.hom
  apply (cancel_mono e.hom).mp
  erw [← show e.hom ≫ s.app (line v a) = s.app (labels v a).rep ≫ e.hom from
    s.naturality e.hom, signedAut_line, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Category.comp_id]

theorem signedRibbon_twist_line (a : G) :
    (signedRibbon v χ hχ).θ.hom.app (line v a) =
      ((χ a : ℂ) * v.val.2 a a) • 𝟙 (line v a) := by
  rw [signedRibbon, RibbonStructure.twist_parameterize ℂ _ _ (signedAut_line v χ hχ a),
    twist_line, smul_smul]

theorem signedRibbon_dimension_line (a : G) :
    ribbonTrace ℂ (signedRibbon v χ hχ) (line v a) (𝟙 _) = (χ a : ℂ) := by
  rw [signedRibbon, RibbonStructure.ribbonTrace_parameterize ℂ _ _ (signedAut_line v χ hχ a),
    dimension, mul_one]

theorem signedRibbon_sMatrix (a b : G) :
    (signedRibbon v χ hχ).sMatrix ℂ (labels v a) (labels v b) =
      (χ a : ℂ) * χ b * (Laws.preMetricForm v.property).pointedS a b := by
  rw [signedRibbon, RibbonStructure.sMatrix_parameterize ℂ _ _ _ _
    (signedAut_rep v χ hχ a) (signedAut_rep v χ hχ b)]
  exact congrArg ((χ a : ℂ) * χ b * ·) (congrFun (congrFun (sMatrix_eq v) a) b)

/-- Changing the dimension signs preserves modularity. -/
theorem signedRibbon_isModular (hm : (Laws.preMetricForm v.property).IsMetric) :
    (signedRibbon v χ hχ).IsModular ℂ := by
  let := BraidedFusionCategory.ofExisting ℂ (RibbonModel v)
  exact (signedRibbon v χ hχ).isModular_iff_isMugerNondegenerate.mpr
    ((ribbon v).isModular_iff_isMugerNondegenerate.mp (isModular v hm))

end AbelianThreeCocycle.RibbonModel
end CatLib
