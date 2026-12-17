/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:45:08 +08:00
-/
module

public import CatLib.TensorCategory.Module.HochschildStepExterior

/-! # The coend relations become ordinary naturality -/

@[expose] public section
noncomputable section
namespace CatLib.InternalHochschild
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite ModuleInternalHom Opposite
open scoped MonoidalLeftAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
universe v l

section
variable {C : Type*} [Category* C] [MonoidalCategory C]
  {X X' Y Y' : C} [dY : HasRightDual Y] [dY' : HasRightDual Y']

/-- Moving an arrow in the source past the right tensor-Hom adjunction. -/
private theorem curve_left (a : X' ⟶ X) (f : X ⊗ Y ⟶ 𝟙_ C) :
    tensorRightHomEquiv X' Y (Yᘁ : C) _ (a ▷ Y ≫ f) = a ≫ tensorRightHomEquiv X Y (Yᘁ : C) _ f := by
  apply (tensorRightHomEquiv X' Y (Yᘁ : C) (𝟙_ C)).symm.injective
  rw [Equiv.symm_apply_apply,tensorRightHomEquiv_symm_naturality,Equiv.symm_apply_apply]

private theorem curve_right (b : Y' ⟶ Y) (f : X ⊗ Y ⟶ 𝟙_ C) :
    tensorRightHomEquiv X Y' (Y'ᘁ : C) _ (X ◁ b ≫ f) = tensorRightHomEquiv X Y (Yᘁ : C) _ f ≫ (𝟙_ C) ◁ bᘁ := by
  simp only [tensorRightHomEquiv, Equiv.coe_fn_mk, comp_whiskerRight, Category.assoc]
  rw [← associator_inv_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
    ← coevaluation_comp_rightAdjointMate, whiskerLeft_comp, Category.assoc,
    associator_inv_naturality_right_assoc, whisker_exchange]

end
attribute [local instance] FiniteMultitensorCategory.reverseTensor
variable (k : Type l) [Field k] {C E : Type*} [Category.{v} C] [Category.{v} E]
  [FiniteMultitensorCategory k C] [Abelian E] [Linear k E] [MonoidalCategory E]
  [MonoidalLeftAction E C] [(actionRight E (𝟙_ C)).Additive] [(actionRight E (𝟙_ C)).Linear k]
  {A : E} (h : ModuleInternalHom E (𝟙_ C) (𝟙_ C) A)
  (T : DeligneTensorProduct.{v,max (v+1) l} k C Cᴹᵒᵖ E) [T.tensor.obj.Monoidal]
local notation "U" => (unmopEquiv C)
local notation "V" => Equivalence.functor (dualKernel (unmopEquiv C))
local notation "Word" => DavydovYetter.Multilinear.Word
local notation "J" => T.tensor.obj
variable (o : T.tensor.obj ⋙ actionRight E (𝟙_ C) ≅ (𝟭 C).prod (unmopEquiv C).functor ⋙ tensor C)
  {n : ℕ} {x y : Word Cᴹᵒᵖ n} (q : Words.Step Cᴹᵒᵖ x y)

namespace Words.Step

/-- The mixed coefficient corresponds to a map from the target positive word to the source. -/
def mixedEquiv : (q.test T V ⟶ A) ≃ₗ[k] ((wordPair n y).1 ⟶ (wordPair n x).1) := by
  letI := wordPairing n x
  exact Linear.homCongr k (q.exteriorIso k T) (Iso.refl A) ≪≫ₗ
    uncurry k h T U o _ _ ≪≫ₗ
    tensorRightHomLinearEquiv k (wordPair n y).1 (unmop (wordPair n x).2) (wordPair n x).1 (𝟙_ C) ≪≫ₗ
    Linear.homCongr k (Iso.refl _) (λ_ _)

theorem mixed_source (f : diagonalProduct T V n x ⟶ A) :
    q.mixedEquiv k h T o (q.source T V ≫ f) = q.positive ≫ componentEquiv k h T o n x f := by
  let := wordPairing n x
  have eq : (q.exteriorIso k T).inv ≫ q.source T V =
      (J).map (q.positive ×ₘ 𝟙 (wordPair n x).2) ≫ (exteriorWordIso k T n x).inv := by
    apply (cancel_mono (exteriorWordIso k T n x).hom).mp
    rw [Category.assoc,source_exterior,Iso.inv_hom_id_assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  simp only [mixedEquiv,componentEquiv,LinearEquiv.trans_apply,Linear.homCongr_apply,
    Iso.refl_hom,Iso.refl_inv,Category.comp_id,Category.id_comp]
  rw [← Category.assoc (q.exteriorIso k T).inv,eq,Category.assoc,uncurry_natural]
  change tensorRightHomEquiv _ _ _ _ ((q.positive ⊗ₘ 𝟙 _) ≫ _) ≫ _ = _
  rw [tensorHom_id]
  let z := uncurry k h T U o _ _ ((exteriorWordIso k T n x).inv ≫ f)
  exact ((curve_left (dY := wordDual x) q.positive z) =≫ _).trans (Category.assoc _ _ _)

theorem mixed_target (f : diagonalProduct T V n y ⟶ A) :
    q.mixedEquiv k h T o (q.target T V ≫ f) = componentEquiv k h T o n y f ≫ q.positive := by
  let := wordPairing n x
  let := wordPairing n y
  have eq : (q.exteriorIso k T).inv ≫ q.target T V =
      (J).map (𝟙 (wordPair n y).1 ×ₘ q.negative) ≫ (exteriorWordIso k T n y).inv := by
    apply (cancel_mono (exteriorWordIso k T n y).hom).mp
    rw [Category.assoc,target_exterior,Iso.inv_hom_id_assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  simp only [mixedEquiv,componentEquiv,LinearEquiv.trans_apply,Linear.homCongr_apply,
    Iso.refl_hom,Iso.refl_inv,Category.comp_id,Category.id_comp]
  rw [← Category.assoc (q.exteriorIso k T).inv,eq,Category.assoc,uncurry_natural]
  change tensorRightHomEquiv _ _ _ _ ((𝟙 _ ⊗ₘ q.negative.unmop) ≫ _) ≫ _ = _
  rw [id_tensorHom]
  let z := uncurry k h T U o _ _ ((exteriorWordIso k T n y).inv ≫ f)
  have mv := (curve_right (dY := wordDual y) (dY' := wordDual x) q.negative.unmop z) =≫
    (λ_ (wordPair n x).1).hom
  rw [Category.assoc,leftUnitor_naturality,← Category.assoc,q.mate] at mv
  exact mv

end Words.Step
end CatLib.InternalHochschild
