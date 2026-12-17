/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:07:46 +08:00
-/
module

public import CatLib.TensorCategory.Module.HochschildPairing

/-! # Tensor products of canonical matrix coefficients -/

@[expose] public section
noncomputable section
namespace CatLib.InternalHochschild
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite ModuleInternalHom Functor.Monoidal MonObj
open scoped CategoryTheory.Prod MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
universe v l

section
variable {C E : Type*} [Category* C] [Category* E] [MonoidalCategory C] [MonoidalCategory E]
variable {J : C × Cᴹᵒᵖ ⥤ E} [J.Monoidal] [MonoidalLeftAction E C]
  (r : RegularEnvelopingAction J) {A : E} (h : ModuleInternalHom E (𝟙_ C) (𝟙_ C) A)

theorem pureForm_injective (P : C × Cᴹᵒᵖ) : Function.Injective (pureForm r h P) := by
  intro f g eq
  apply h.homEquiv.injective
  exact (cancel_epi (r.orbit.inv.app P)).mp eq

theorem pureForm_natural {P Q : C × Cᴹᵒᵖ} (f : P ⟶ Q) (a : J.obj Q ⟶ A) :
    pureForm r h P (J.map f ≫ a) = (f.1 ⊗ₘ f.2.unmop) ≫ pureForm r h Q a := by
  have n : (f.1 ⊗ₘ f.2.unmop) ≫ r.orbit.inv.app Q = r.orbit.inv.app P ≫ J.map f ⊵ₗ (𝟙_ C) :=
    r.orbit.inv.naturality f
  unfold pureForm
  rw [h.homEquiv_comp]
  change r.orbit.inv.app P ≫ J.map f ⊵ₗ (𝟙_ C) ≫ h.homEquiv a = _
  simpa only [Category.assoc] using n.symm =≫ h.homEquiv a

end

section
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
/-- Pair the two entries corresponding to the identity of a dual object. -/
abbrev coefficientPair (X : Cᴹᵒᵖ) : C × Cᴹᵒᵖ := (((unmop X)ᘁ : C), X)

/-- The positive variable of a product of coefficients is the right dual of the
reversed product of the negative variables. -/
def coefficientDualIso (X Y : Cᴹᵒᵖ) :
    ((unmop X)ᘁ : C) ⊗ ((unmop Y)ᘁ : C) ≅ (unmop (X ⊗ Y))ᘁ :=
  rightDualIso (ExactPairing.tensor : ExactPairing ((unmop Y) ⊗ (unmop X)) _) (HasRightDual.exact (X := unmop (X ⊗ Y)))

end

attribute [local instance] FiniteMultitensorCategory.reverseTensor
variable (k : Type l) [Field k] {C E : Type*} [Category.{v} C] [Category.{v} E]
  [FiniteMultitensorCategory k C] [Abelian E] [Linear k E] [MonoidalCategory E]
  [MonoidalLeftAction E C] [(actionRight E (𝟙_ C)).Additive] [(actionRight E (𝟙_ C)).Linear k]
  {A : E} (h : ModuleInternalHom E (𝟙_ C) (𝟙_ C) A)
  (T : DeligneTensorProduct.{v,max (v+1) l} k C Cᴹᵒᵖ E) [T.tensor.obj.Monoidal]
  (r : RegularEnvelopingAction T.tensor.obj)
local notation "H" => algebraKernel k h T (unmopEquiv C) r.orbit
local notation "J" => T.tensor.obj

theorem pureForm_coefficient (X : Cᴹᵒᵖ) :
    pureForm r h (coefficientPair X) ((H).coefficient X) = ε_ (unmop X) ((unmop X)ᘁ) := by
  exact (congrArg (r.orbit.inv.app (coefficientPair X) ≫ ·)
    (coefficient_eval k h T (unmopEquiv C) r.orbit X)).trans ((r.orbit.app (coefficientPair X)).inv_hom_id_assoc _)

/-- Multiplying the coefficients of two objects gives the coefficient of their tensor product.
The displayed comparison identifies the two choices of its right dual. -/
theorem coefficient_mul (X Y : Cᴹᵒᵖ) :
    ((H).coefficient X ⊗ₘ (H).coefficient Y) ≫ μ[(endAlgebra h).X] =
      (μIso (J) (coefficientPair X) (coefficientPair Y)).hom ≫
      (J).map ((coefficientDualIso X Y).hom ×ₘ 𝟙 (X ⊗ Y)) ≫ (H).coefficient (X ⊗ Y) := by
  apply (cancel_epi (μIso (J) (coefficientPair X) (coefficientPair Y)).inv).mp
  rw [Iso.inv_hom_id_assoc]
  apply pureForm_injective r h ((coefficientPair X) ⊗ (coefficientPair Y))
  rw [pureForm_mul, pureForm_coefficient, pureForm_coefficient, pureForm_natural, pureForm_coefficient]
  change nestForm (P := coefficientPair X) (Q := coefficientPair Y) _ _ =
    ((coefficientDualIso X Y).hom ⊗ₘ 𝟙 _) ≫ _
  rw [tensorHom_id]
  refine Eq.trans ?_ (rightDualIso_evaluation (ExactPairing.tensor : ExactPairing (unmop Y ⊗ unmop X)
    (((unmop X)ᘁ : C) ⊗ ((unmop Y)ᘁ : C))) (HasRightDual.exact (X := unmop (X ⊗ Y)))).symm
  change nestForm (P := coefficientPair X) (Q := coefficientPair Y) _ _ = ε_ (unmop Y ⊗ unmop X) _
  simpa using nestForm_contract (X := unmop X) (Y := unmop Y) (𝟙 ((unmop X)ᘁ : C)) (𝟙 ((unmop Y)ᘁ : C))

end CatLib.InternalHochschild
