/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Scalar dimensions in a pivotal category whose unit object has scalar endomorphisms.
-/
public import Canon.Lemmas.Center.Mate
public import Canon.Lemmas.TensorCat.EndScalar
public import Canon.Lemmas.TensorCat.PivotalTrace

@[expose] public section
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

namespace CategoryTheory

namespace PivotalCategoryB

section Compat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

attribute [local instance] leftDualPairing

section

variable {A A' B B' : C} [ExactPairing A A'] [ExactPairing A' A] [ExactPairing B B']
  [ExactPairing B' B]

end

end Compat

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]

/-- The scalar dimension is the scalar trace of the identity. -/
theorem scalarDim_eq_scalarTrace_id (X : C) : scalarDim k X = scalarTrace k (𝟙 X) :=
  rfl

/-- The scalar trace is cyclic. -/
theorem scalarTrace_comp_comm {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) :
    scalarTrace k (f ≫ g) = scalarTrace k (g ≫ f) := by
  rw [scalarTrace, scalarTrace, leftTrace_comp_comm]

/-- Isomorphic objects have the same scalar dimension. -/
theorem scalarDim_eq_of_iso {X Y : C} (e : X ≅ Y) : scalarDim k X = scalarDim k Y := by
  rw [scalarDim_eq_scalarTrace_id, scalarDim_eq_scalarTrace_id, ← e.hom_inv_id,
    scalarTrace_comp_comm, e.inv_hom_id]

variable [MonoidalPreadditive C]

/-- The scalar trace of the zero morphism is zero. -/
theorem scalarTrace_zero (X : C) : scalarTrace k (0 : X ⟶ X) = 0 := by
  rw [scalarTrace, leftTrace_zero, TensorCat.endScalar_zero]

variable [MonoidalLinear k C] (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))

include hunit

omit [MonoidalLinear k C] in
/-- The scalar trace is additive. -/
theorem scalarTrace_add {X : C} (f g : X ⟶ X) :
    scalarTrace k (f + g) = scalarTrace k f + scalarTrace k g := by
  rw [scalarTrace, scalarTrace, scalarTrace, leftTrace_add, TensorCat.endScalar_add hunit]

/-- The left trace of the identity of a tensor product is the dimension of the first factor
times the left trace of the identity of the second. -/
theorem leftTrace_id_tensor (X Y : C) :
    leftTrace (𝟙 (X ⊗ Y)) = scalarDim k X • leftTrace (𝟙 Y) := by
  have h1 : @Pivotal.leftTrace C _ _ X (Xᘁ : C) _ (leftDualPairing X) (𝟙 X) =
      scalarDim k X • 𝟙 (𝟙_ C) := by
    rw [← leftTrace_eq]
    exact (TensorCat.endScalar_smul_id_eq hunit (dim X)).symm
  rw [leftTrace_tensor, @Pivotal.leftPartialTrace_id C _ _ X (Xᘁ : C) _ (leftDualPairing X) Y,
    h1, MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Iso.inv_hom_id, leftTrace_smul]

/-- The scalar dimension is multiplicative. -/
theorem scalarDim_tensor (X Y : C) : scalarDim k (X ⊗ Y) = scalarDim k X * scalarDim k Y := by
  rw [scalarDim, dim, leftTrace_id_tensor k hunit, TensorCat.endScalar_smul hunit]
  rfl

/-- The scalar dimension of the unit object is `1`. -/
theorem scalarDim_unit : scalarDim k (𝟙_ C) = 1 := by
  have h1 : scalarDim k (𝟙_ C) = scalarDim k (𝟙_ C) * scalarDim k (𝟙_ C) := by
    rw [← scalarDim_tensor k hunit]
    exact scalarDim_eq_of_iso k (λ_ (𝟙_ C)).symm
  have h2 : scalarDim k (𝟙_ C) ≠ 0 := by
    have := isIso_dim_unit (C := C)
    exact TensorCat.endScalar_ne_zero_of_isIso hunit (dim (𝟙_ C))
  exact (mul_right_cancel₀ h2 (h1.symm.trans (one_mul _).symm))

/-- The scalar dimension of the right dual `Xᘁ` is the scalar of the right trace of the
identity of `X`. -/
theorem scalarDim_rightDual (X : C) :
    scalarDim k (Xᘁ : C) = TensorCat.endScalar k (rightTrace (𝟙 X)) := by
  let _ := leftDualPairing X
  -- the endomorphism `ε ≫ η` of `X ⊗ Xᘁ`, traced in two ways
  have h1 : leftTrace (ε_ (Xᘁ : C) X ≫ η_ X (Xᘁ : C)) = leftTrace (rightTrace (𝟙 X)) := by
    rw [leftTrace_comp_comm, rightTrace_eq]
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
  have h3 : leftTrace (ε_ (Xᘁ : C) X ≫ η_ X (Xᘁ : C)) = dim (Xᘁ : C) := by
    rw [leftTrace_tensor, h2]
    rfl
  have h4 : leftTrace (rightTrace (𝟙 X)) =
      TensorCat.endScalar k (rightTrace (𝟙 X)) • dim (𝟙_ C) := by
    conv_lhs => rw [← TensorCat.endScalar_smul_id_eq hunit (rightTrace (𝟙 X)), leftTrace_smul]
    rfl
  rw [scalarDim, ← h3, h1, h4, TensorCat.endScalar_smul hunit]
  have h5 : TensorCat.endScalar k (dim (𝟙_ C)) = 1 := scalarDim_unit k hunit
  rw [h5, mul_one]

/-- In a spherical category an object and its right dual have the same scalar dimension. -/
theorem scalarDim_rightDual_of_isSpherical [IsSpherical C] (X : C) :
    scalarDim k (Xᘁ : C) = scalarDim k X := by
  rw [scalarDim_rightDual k hunit, ← IsSpherical.leftTrace_eq_rightTrace]
  rfl

attribute [local instance] leftDualPairing

end PivotalCategoryB

end CategoryTheory
