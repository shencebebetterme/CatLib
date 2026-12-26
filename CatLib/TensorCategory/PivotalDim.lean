/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Scalar dimensions in a pivotal category whose unit object has scalar endomorphisms.
-/
public import CatLib.TensorCategory.Center.Averaging.Mate
public import CatLib.TensorCategory.UnitScalar
public import CatLib.TensorCategory.PivotalTrace

@[expose] public section
set_option backward.isDefEq.respectTransparency false
/-! # Scalar dimensions in a pivotal category -/

open CategoryTheory MonoidalCategory

universe w v u

namespace Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The left partial trace of the identity of `X ⊗ V` is the left trace of the identity of
`X`, acting on `V`. -/
theorem leftPartialTrace_id (X X' : C) [ExactPairing X X'] [ExactPairing X' X] (V : C) :
    leftPartialTrace X X' (𝟙 (X ⊗ V)) =
      (λ_ V).inv ≫ leftTrace X X' (𝟙 X) ▷ V ≫ (λ_ V).hom := by
  dsimp only [leftPartialTrace, leftTrace]
  monoidal

end Pivotal

namespace CatLib.ChosenPivotal
open CategoryTheory MonoidalCategory

section Compat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalStructure C]

attribute [local instance] leftDualPairing

section

variable {A A' B B' : C} [ExactPairing A A'] [ExactPairing A' A] [ExactPairing B B']
  [ExactPairing B' B]

end

end Compat

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalStructure C] [Preadditive C] [Linear k C]

/-- The scalar dimension is the scalar trace of the identity. -/
theorem scalarRightDim_eq_scalarRightTrace_id (X : C) : scalarRightDim k X = scalarRightTrace k (𝟙 X) :=
  rfl

/-- The scalar trace is cyclic. -/
theorem scalarRightTrace_comp_comm {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) :
    scalarRightTrace k (f ≫ g) = scalarRightTrace k (g ≫ f) := by
  rw [scalarRightTrace, scalarRightTrace, rightTrace_comp_comm]

/-- Isomorphic objects have the same scalar dimension. -/
theorem scalarRightDim_eq_of_iso {X Y : C} (e : X ≅ Y) : scalarRightDim k X = scalarRightDim k Y := by
  rw [scalarRightDim_eq_scalarRightTrace_id, scalarRightDim_eq_scalarRightTrace_id, ← e.hom_inv_id,
    scalarRightTrace_comp_comm, e.inv_hom_id]

variable [MonoidalPreadditive C]

/-- The scalar trace of the zero morphism is zero. -/
theorem scalarRightTrace_zero (X : C) : scalarRightTrace k (0 : X ⟶ X) = 0 := by
  rw [scalarRightTrace, rightTrace_zero, CatLib.endScalar_zero]

variable [MonoidalLinear k C] (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))

include hunit

omit [MonoidalLinear k C] in
/-- The scalar trace is additive. -/
theorem scalarRightTrace_add {X : C} (f g : X ⟶ X) :
    scalarRightTrace k (f + g) = scalarRightTrace k f + scalarRightTrace k g := by
  rw [scalarRightTrace, scalarRightTrace, scalarRightTrace, rightTrace_add, CatLib.endScalar_add hunit]

/-- The right trace of the identity of a tensor product is the dimension of the first factor
times the left trace of the identity of the second. -/
theorem rightTrace_id_tensor (X Y : C) :
    rightTrace (𝟙 (X ⊗ Y)) = scalarRightDim k X • rightTrace (𝟙 Y) := by
  have h1 : @Pivotal.leftTrace C _ _ X (Xᘁ : C) _ (leftDualPairing X) (𝟙 X) =
      scalarRightDim k X • 𝟙 (𝟙_ C) := by
    rw [← rightTrace_eq]
    exact (CatLib.endScalar_smul_id_eq hunit (rightDim X)).symm
  rw [rightTrace_tensor, @Pivotal.leftPartialTrace_id C _ _ X (Xᘁ : C) _ (leftDualPairing X) Y,
    h1, MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Iso.inv_hom_id, rightTrace_smul]

/-- The scalar dimension is multiplicative. -/
theorem scalarRightDim_tensor (X Y : C) : scalarRightDim k (X ⊗ Y) = scalarRightDim k X * scalarRightDim k Y := by
  rw [scalarRightDim, rightDim, rightTrace_id_tensor k hunit, CatLib.endScalar_smul]
  rfl

/-- The scalar dimension of the unit object is `1`. -/
theorem scalarRightDim_unit : scalarRightDim k (𝟙_ C) = 1 := by
  have h1 : scalarRightDim k (𝟙_ C) = scalarRightDim k (𝟙_ C) * scalarRightDim k (𝟙_ C) := by
    rw [← scalarRightDim_tensor k hunit]
    exact scalarRightDim_eq_of_iso k (λ_ (𝟙_ C)).symm
  have h2 : scalarRightDim k (𝟙_ C) ≠ 0 := by
    have := isIso_rightDim_unit (C := C)
    exact CatLib.endScalar_ne_zero_of_isIso hunit (rightDim (𝟙_ C))
  exact (mul_right_cancel₀ h2 (h1.symm.trans (one_mul _).symm))

/-- The scalar dimension of the right dual `Xᘁ` is the scalar of the right trace of the
identity of `X`. -/
theorem scalarRightDim_rightDual (X : C) :
    scalarRightDim k (Xᘁ : C) = CatLib.endScalar k (leftTrace (𝟙 X)) := by
  let _ := leftDualPairing X
  -- the endomorphism `ε ≫ η` of `X ⊗ Xᘁ`, traced in two ways
  have h1 : rightTrace (ε_ (Xᘁ : C) X ≫ η_ X (Xᘁ : C)) = rightTrace (leftTrace (𝟙 X)) := by
    rw [rightTrace_comp_comm, leftTrace_eq]
    dsimp only [Pivotal.rightTrace]
    rw [id_whiskerRight, Category.id_comp]
  have h2 : Pivotal.leftPartialTrace X (Xᘁ : C) (ε_ (Xᘁ : C) X ≫ η_ X (Xᘁ : C)) =
      𝟙 (Xᘁ : C) := by
    dsimp only [Pivotal.leftPartialTrace]
    calc
      _ = 𝟙 _ ⊗≫ (η_ (Xᘁ : C) X ▷ (Xᘁ : C) ⊗≫ (Xᘁ : C) ◁ ε_ (Xᘁ : C) X) ⊗≫
            ((Xᘁ : C) ◁ η_ X (Xᘁ : C) ⊗≫ ε_ X (Xᘁ : C) ▷ (Xᘁ : C)) ⊗≫ 𝟙 _ := by
        monoidal
      _ = _ := by
        rw [ExactPairing.evaluation_coevaluation'', ExactPairing.coevaluation_evaluation'']
        monoidal
  have h3 : rightTrace (ε_ (Xᘁ : C) X ≫ η_ X (Xᘁ : C)) = rightDim (Xᘁ : C) := by
    rw [rightTrace_tensor, h2]
  have h4 : rightTrace (leftTrace (𝟙 X)) =
      CatLib.endScalar k (leftTrace (𝟙 X)) • rightDim (𝟙_ C) := by
    conv_lhs => rw [← CatLib.endScalar_smul_id_eq hunit (leftTrace (𝟙 X)), rightTrace_smul]
  rw [scalarRightDim, ← h3, h1, h4, CatLib.endScalar_smul]
  have h5 : CatLib.endScalar k (rightDim (𝟙_ C)) = 1 := scalarRightDim_unit k hunit
  rw [h5, mul_one]

/-- In a spherical category an object and its right dual have the same scalar dimension. -/
theorem scalarRightDim_rightDual_of_isSpherical [TraceSpherical C] (X : C) :
    scalarRightDim k (Xᘁ : C) = scalarRightDim k X := by
  rw [scalarRightDim_rightDual k hunit, ChosenPivotal.trace_eq]
  rfl

attribute [local instance] leftDualPairing

end CatLib.ChosenPivotal
