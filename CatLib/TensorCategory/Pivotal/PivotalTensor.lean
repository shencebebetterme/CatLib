/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.PivotalDimension

/-! # Tensor multiplicativity of the pivotal dimension -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
open CatLib

namespace CatLib.FusionCenter

set_option backward.isDefEq.respectTransparency false
open scoped MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- After cancelling the comparison maps between duals, closing the tensor
pivotal map uses the tensor-product cup and cap. -/
private theorem pivotalTensorClosure [RightRigidCategory C] {X Y : C} (x : X ⟶ ((Xᘁ : C)ᘁ : C)) (y : Y ⟶ ((Yᘁ : C)ᘁ : C)) :
    (leftQuantumTrace ((x ⊗ₘ y) ≫ (doubleDualTensor X Y).hom)).asHom =
      (ExactPairing.tensor (X₁ := X) (Y₁ := Xᘁ) (X₂ := Y) (Y₂ := Yᘁ)).coevaluation' ≫
        (x ⊗ₘ y) ▷ ((Yᘁ : C) ⊗ (Xᘁ : C)) ≫
        (ExactPairing.tensor (X₁ := (Yᘁ : C)) (Y₁ := ((Yᘁ : C)ᘁ : C))
          (X₂ := (Xᘁ : C)) (Y₂ := ((Xᘁ : C)ᘁ : C))).evaluation' := by
  let e := rightDualTensorIso X Y
  let a := rightDualTensorIso (Yᘁ : C) (Xᘁ : C)
  have cup := rightDualIso_coevaluation (HasRightDual.exact (X := X ⊗ Y))
    (ExactPairing.tensor (X₁ := X) (Y₁ := Xᘁ) (X₂ := Y) (Y₂ := Yᘁ))
  have cap := rightDualIso_evaluation
    (ExactPairing.tensor (X₁ := (Yᘁ : C)) (Y₁ := ((Yᘁ : C)ᘁ : C))
      (X₂ := (Xᘁ : C)) (Y₂ := ((Xᘁ : C)ᘁ : C)))
    (HasRightDual.exact (X := (Yᘁ : C) ⊗ (Xᘁ : C)))
  change a.inv ▷ _ ≫ ε_ ((Yᘁ : C) ⊗ (Xᘁ : C)) _ = _ at cap
  change η_ (X ⊗ Y) _ ≫ (X ⊗ Y) ◁ e.hom = _ at cup
  change η_ (X ⊗ Y) ((X ⊗ Y)ᘁ) ≫ ((x ⊗ₘ y) ≫ a.inv ≫ (e.hom)ᘁ) ▷ ((X ⊗ Y)ᘁ : C) ≫
    ε_ ((X ⊗ Y)ᘁ : C) (((X ⊗ Y)ᘁ : C)ᘁ) = _
  simp only [comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation]
  rw [← whisker_exchange_assoc, ← whisker_exchange_assoc, ← Category.assoc, cup, cap]

variable (k : Type*) [Field k] [Abelian C] [Linear k C] [MonoidalPreadditive C]
  [RigidCategory C] [IsFusionCategory k C]

/-- The closed quantum trace acts on the tensor unit by its scalar quantum dimension. -/
theorem quantumDimension_asHom {X : C} (x : X ⟶ (doubleDual C).obj X) :
    (leftQuantumTrace x).asHom = quantumDimension k x • 𝟙 _ := by
  have h := (TensorCategory.unitEndEquiv (k := k) (C := C)).apply_symm_apply (leftQuantumTrace x)
  change algebraMap k (End (𝟙_ C)) (quantumDimension k x) = _ at h
  simpa [Algebra.algebraMap_eq_smul_one] using (congrArg End.asHom h).symm

/-- The pivotal dimension is multiplicative on tensor products. The inner
closed strand is the scalar dimension of the second factor. -/
theorem quantumDimension_tensor {X Y : C} (x : X ⟶ ((Xᘁ : C)ᘁ : C)) (y : Y ⟶ ((Yᘁ : C)ᘁ : C)) :
    quantumDimension k ((x ⊗ₘ y) ≫ (doubleDualTensor X Y).hom) = quantumDimension k x * quantumDimension k y := by
  let evY := ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C)
  let evX := ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)
  have hY : η_ Y (Yᘁ) ≫ y ▷ (Yᘁ : C) ≫ evY = quantumDimension k y • 𝟙 _ :=
    quantumDimension_asHom k y
  have eq : (leftQuantumTrace ((x ⊗ₘ y) ≫ (doubleDualTensor X Y).hom)).asHom = quantumDimension k y • (leftQuantumTrace x).asHom := by
    rw [pivotalTensorClosure x y]
    calc
      _ = η_ X (Xᘁ) ⊗≫ (X ◁ η_ Y (Yᘁ)) ▷ (Xᘁ : C) ⊗≫
          (X ◁ (y ▷ (Yᘁ : C))) ▷ (Xᘁ : C) ⊗≫
          (x ▷ (((Yᘁ : C)ᘁ : C) ⊗ (Yᘁ : C)) ≫ ((Xᘁ : C)ᘁ : C) ◁ evY) ▷ (Xᘁ : C) ⊗≫ evX := by
        change (η_ X (Xᘁ) ⊗≫ (X ◁ η_ Y (Yᘁ)) ▷ (Xᘁ : C) ⊗≫
            𝟙 ((X ⊗ Y) ⊗ (Yᘁ : C) ⊗ (Xᘁ : C))) ≫ (x ⊗ₘ y) ▷ _ ≫
            (𝟙 ((((Xᘁ : C)ᘁ : C) ⊗ ((Yᘁ : C)ᘁ : C)) ⊗ (Yᘁ : C) ⊗ (Xᘁ : C)) ⊗≫
              ((Xᘁ : C)ᘁ : C) ◁ (evY ▷ (Xᘁ : C)) ⊗≫ evX) = _
        rw [tensorHom_def']
        monoidal
      _ = η_ X (Xᘁ) ≫ ((ρ_ X).inv ≫ X ◁ (η_ Y (Yᘁ) ≫ y ▷ (Yᘁ : C) ≫ evY) ≫
          (ρ_ X).hom) ▷ (Xᘁ : C) ≫ x ▷ (Xᘁ : C) ≫ evX := by
        rw [← whisker_exchange]
        monoidal
      _ = _ := by rw [hY]; simp [Linear.smul_comp, Linear.comp_smul]; rfl
  change (TensorCategory.unitEndEquiv (k := k) (C := C)).symm (leftQuantumTrace ((x ⊗ₘ y) ≫ (doubleDualTensor X Y).hom)) = _
  rw [show leftQuantumTrace ((x ⊗ₘ y) ≫ (doubleDualTensor X Y).hom) = quantumDimension k y • leftQuantumTrace x from End.ext eq, map_smul, smul_eq_mul]
  exact mul_comm _ _

/-- The dimension attached to a pivotal structure is multiplicative. -/
theorem pivotalDimension_tensor (p : PivotalStructure C) (X Y : C) :
    pivotalDimension k p (X ⊗ Y) = pivotalDimension k p X * pivotalDimension k p Y := by
  change quantumDimension k (p.iso.hom.app (X ⊗ Y)) = _
  rw [p.tensor]
  exact quantumDimension_tensor k _ _

end CatLib.FusionCenter
