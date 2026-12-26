/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Pivotal.Linearity
public import CatLib.TensorCategory.Rigidity.DualPairing
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

@[expose] public section
set_option backward.isDefEq.respectTransparency false
/-! # Lemmas on quantum traces and pivotal structures -/

open CategoryTheory MonoidalCategory ExactPairing

namespace CatLib.FusionCategory

open CatLib.ChosenPivotal (pivotalIso)

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

attribute [local instance 10000] RightRigidCategory.rightDual

/-- Cyclicity of the left quantum trace. -/
theorem leftQuantumTrace_comp {X Y : C} (c : X ⟶ Y) (a : Y ⟶ (Xᘁ)ᘁ) :
    quantumTraceToDoubleDual (c ≫ a) = quantumTraceToDoubleDual (a ≫ (cᘁ)ᘁ) :=
  congrArg End.asHom (FusionCenter.leftQuantumTrace_cyclic c a)

/-- Cyclicity of the right quantum trace. -/
theorem rightQuantumTrace_comp {X Y : C} (c : X ⟶ Y) (b : (Yᘁ)ᘁ ⟶ X) :
    inverseQuantumTrace (b ≫ c) = inverseQuantumTrace ((cᘁ)ᘁ ≫ b) := by
  unfold inverseQuantumTrace
  rw [whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc,
    coevaluation_comp_rightAdjointMate_assoc (cᘁ), ← whisker_exchange_assoc,
    rightAdjointMate_comp_evaluation c]

/-- The right trace of `b` is the left trace of its transpose. -/
theorem leftQuantumTrace_rightAdjointMate {X : C} (b : (Xᘁ)ᘁ ⟶ X) :
    quantumTraceToDoubleDual (X := Xᘁ) (bᘁ) = inverseQuantumTrace b := by
  unfold quantumTraceToDoubleDual leftQuantumTrace inverseQuantumTrace
  rw [rightAdjointMate_comp_evaluation b]

theorem evaluation_unit :
    ε_ (𝟙_ C) (𝟙_ C)ᘁ = (FusionCenter.unitRightDual (C := C)).hom ▷ 𝟙_ C ≫ (ρ_ (𝟙_ C)).hom :=
  (rightDualIso_hom_comp_evaluation HasRightDual.exact exactPairingUnit).symm

/-- The transpose of a state `g : 𝟙_ C ⟶ W` is the evaluation against it. -/
theorem rightAdjointMate_state {W : C} (g : 𝟙_ C ⟶ W) :
    gᘁ ≫ (FusionCenter.unitRightDual (C := C)).hom = (ρ_ Wᘁ).inv ≫ Wᘁ ◁ g ≫ ε_ W Wᘁ := by
  rw [← rightAdjointMate_comp_evaluation g, evaluation_unit, Iso.eq_inv_comp,
    ← rightUnitor_naturality, comp_whiskerRight, Category.assoc]

theorem rightDualTensorIso_hom_comp_evaluation (X Y : C) :
    (rightDualTensorIso X Y).hom ▷ (X ⊗ Y) ≫
      @ExactPairing.evaluation C _ _ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) ExactPairing.tensor =
      ε_ (X ⊗ Y) (X ⊗ Y)ᘁ :=
  rightDualIso_hom_comp_evaluation _ _

theorem rightDualTensorIso_inv_comp_evaluation (X Y : C) :
    (rightDualTensorIso X Y).inv ▷ (X ⊗ Y) ≫ ε_ (X ⊗ Y) (X ⊗ Y)ᘁ =
      @ExactPairing.evaluation C _ _ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) ExactPairing.tensor := by
  rw [← rightDualTensorIso_hom_comp_evaluation, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
    id_whiskerRight, Category.id_comp]

theorem tensor_evaluation (X Y : C) :
    @ExactPairing.evaluation C _ _ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) ExactPairing.tensor =
      (𝟙 ((Yᘁ ⊗ Xᘁ) ⊗ X ⊗ Y) ⊗≫ Yᘁ ◁ (ε_ X Xᘁ ▷ Y) ⊗≫ ε_ Y Yᘁ) :=
  rfl

/-- The double dual applied to a pairing `A ⊗ B ⟶ 𝟙_ C`, through any state `g` representing
the transpose of the pairing. -/
theorem doubleDual_pairing {A B : C} (f : A ⊗ B ⟶ 𝟙_ C) (g : 𝟙_ C ⟶ (Bᘁ : C) ⊗ (Aᘁ : C))
    (hg : g ▷ (A ⊗ B) ≫
      @ExactPairing.evaluation C _ _ (A ⊗ B) (Bᘁ ⊗ Aᘁ) ExactPairing.tensor =
        (λ_ (A ⊗ B)).hom ≫ f) :
    (doubleDualTensor A B).hom ≫ (fᘁ)ᘁ ≫ (FusionCenter.doubleDualUnit (C := C)).inv =
      (ρ_ _).inv ≫ (((Aᘁ)ᘁ : C) ⊗ ((Bᘁ)ᘁ : C)) ◁ g ≫
        @ExactPairing.evaluation C _ _ ((Bᘁ : C) ⊗ (Aᘁ : C)) (((Aᘁ)ᘁ : C) ⊗ ((Bᘁ)ᘁ : C))
          ExactPairing.tensor := by
  have hA : (FusionCenter.unitRightDual (C := C)).inv ≫ fᘁ ≫ (rightDualTensorIso A B).hom = g := by
    let : ExactPairing (A ⊗ B) (Bᘁ ⊗ Aᘁ) := ExactPairing.tensor
    apply hom_rightDual_ext (X := A ⊗ B)
    rw [hg, comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
      rightDualTensorIso_hom_comp_evaluation, rightAdjointMate_comp_evaluation,
      ← whisker_exchange_assoc, evaluation_unit, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
      id_whiskerRight, Category.id_comp, unitors_equal.symm, leftUnitor_naturality]
  calc
    _ = (rightDualTensorIso Bᘁ Aᘁ).inv ≫
        ((FusionCenter.unitRightDual (C := C)).inv ≫ fᘁ ≫ (rightDualTensorIso A B).hom)ᘁ ≫
          (FusionCenter.unitRightDual (C := C)).hom := by
      simp [doubleDualTensor, FusionCenter.doubleDualUnit, dualIso, comp_rightAdjointMate]
    _ = (rightDualTensorIso Bᘁ Aᘁ).inv ≫ gᘁ ≫ (FusionCenter.unitRightDual (C := C)).hom := by rw [hA]
    _ = _ := by
      rw [rightAdjointMate_state, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
        rightDualTensorIso_inv_comp_evaluation]

/-- Closing the inverse of the double-dual unit comparison gives the identity. -/
theorem inverseQuantumTrace_doubleDualUnit :
    inverseQuantumTrace (FusionCenter.doubleDualUnit (C := C)).inv = 𝟙 (𝟙_ C) := by
  have hη : η_ (𝟙_ C) (𝟙_ C)ᘁ ≫ (𝟙_ C) ◁ (FusionCenter.unitRightDual (C := C)).hom =
      (ρ_ (𝟙_ C)).inv :=
    rightDualIso_coevaluation (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit
  simp only [inverseQuantumTrace, FusionCenter.doubleDualUnit, dualIso, Iso.trans_inv,
    Iso.symm_inv, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [coevaluation_comp_rightAdjointMate_assoc, ← whisker_exchange_assoc, reassoc_of% hη,
    evaluation_unit, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp,
    Iso.inv_hom_id]

variable [p : PivotalStructure C]

theorem pivotalIso_rightDual (X : C) : (pivotalIso Xᘁ).hom = (pivotalIso X).invᘁ :=
  pivotal_dual_component p (Iso.ext (pivotal_unit_component p)) X

theorem catTrace_id (X : C) : ChosenPivotal.leftTrace (𝟙 X) = ChosenPivotal.dim X :=
  p.leftTrace_id X

theorem catDim_rightDual (X : C) : ChosenPivotal.dim Xᘁ = ChosenPivotal.rightTrace (𝟙 X) :=
  (p.rightTrace_id X).symm

theorem catDim_rightDual_eq [TraceSpherical C] (X : C) : ChosenPivotal.dim Xᘁ = ChosenPivotal.dim X :=
  congrArg End.asHom ((Fact.out : p.IsTraceSpherical).isSpherical X).symm

theorem catDim_congr {X Y : C} (e : X ≅ Y) : ChosenPivotal.dim X = ChosenPivotal.dim Y :=
  congrArg End.asHom (FusionCenter.pivotalDimension_iso p e)

theorem catDim_unit : ChosenPivotal.dim (𝟙_ C) = 𝟙 (𝟙_ C) := by
  change (leftQuantumTrace (p.iso.hom.app (𝟙_ C))).asHom = _
  rw [pivotal_unit_component, FusionCenter.leftQuantumTrace_doubleDualUnit]
  rfl

/-- The trace is multiplicative on tensor products, once the trace of the right-hand factor
commutes with the left-hand object. -/
theorem catTrace_tensor {X Y : C} (f : X ⟶ X) (g : Y ⟶ Y)
    (hcentral : X ◁ ChosenPivotal.leftTrace g = (ρ_ X).hom ≫ (λ_ X).inv ≫ ChosenPivotal.leftTrace g ▷ X ≫
      (λ_ X).hom ≫ (ρ_ X).inv) :
    ChosenPivotal.leftTrace (f ⊗ₘ g) = ChosenPivotal.leftTrace g ≫ ChosenPivotal.leftTrace f := by
  let T := rightDualTensorIso X Y
  let : ExactPairing (X ⊗ Y) ((Yᘁ : C) ⊗ (Xᘁ : C)) := ExactPairing.tensor
  have hη : η_ (X ⊗ Y) (X ⊗ Y)ᘁ ≫ (X ⊗ Y) ◁ T.hom =
      η_ (X ⊗ Y) ((Yᘁ : C) ⊗ (Xᘁ : C)) := by
    have := @coevaluation_comp_rightAdjointMate C _ _ (X ⊗ Y) (X ⊗ Y)
      ⟨(Yᘁ : C) ⊗ (Xᘁ : C)⟩ (RightRigidCategory.rightDual _) (𝟙 _)
    simp only [id_whiskerRight, Category.comp_id] at this
    exact this
  set a := f ≫ (pivotalIso X).hom with ha
  set b := g ≫ (pivotalIso Y).hom with hb
  calc
    ChosenPivotal.leftTrace (f ⊗ₘ g)
      = η_ (X ⊗ Y) (X ⊗ Y)ᘁ ≫
          ((a ⊗ₘ b) ≫ (doubleDualTensor X Y).hom) ▷ (X ⊗ Y)ᘁ ≫
          ε_ (X ⊗ Y)ᘁ ((X ⊗ Y)ᘁ)ᘁ := by
      rw [ChosenPivotal.leftTrace_formula, quantumTraceToDoubleDual, leftQuantumTrace, ha, hb, ← tensorHom_comp_tensorHom,
        ← ChosenPivotal.pivotalIso_tensor]
      simp
    _ = η_ (X ⊗ Y) ((Yᘁ : C) ⊗ (Xᘁ : C)) ≫ (a ⊗ₘ b) ▷ ((Yᘁ : C) ⊗ (Xᘁ : C)) ≫
          @ExactPairing.evaluation C _ _ ((Yᘁ : C) ⊗ (Xᘁ : C))
            (((Xᘁ)ᘁ : C) ⊗ ((Yᘁ)ᘁ : C)) ExactPairing.tensor := by
      simp only [doubleDualTensor, dualIso, Iso.trans_hom, Iso.symm_hom,
        comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation]
      rw [← whisker_exchange_assoc, ← whisker_exchange_assoc, reassoc_of% hη,
        rightDualTensorIso_inv_comp_evaluation]
    _ = η_ X Xᘁ ⊗≫ (X ◁ ChosenPivotal.leftTrace g) ▷ (Xᘁ : C) ⊗≫ a ▷ (Xᘁ : C) ⊗≫ ε_ Xᘁ (Xᘁ)ᘁ := by
      rw [ChosenPivotal.leftTrace_formula, ← hb, quantumTraceToDoubleDual, leftQuantumTrace, tensor_evaluation, tensorHom_def']
      change (η_ X Xᘁ ⊗≫ (X ◁ η_ Y Yᘁ) ▷ (Xᘁ : C) ⊗≫ 𝟙 _) ≫ _ = _
      calc
        _ = η_ X Xᘁ ⊗≫ (X ◁ (η_ Y Yᘁ ≫ b ▷ (Yᘁ : C))) ▷ (Xᘁ : C) ⊗≫
            (a ▷ ((((Yᘁ)ᘁ : C) ⊗ (Yᘁ : C)) ⊗ (Xᘁ : C)) ≫
              ((Xᘁ)ᘁ : C) ◁ (ε_ Yᘁ (Yᘁ)ᘁ ▷ (Xᘁ : C))) ⊗≫ ε_ Xᘁ (Xᘁ)ᘁ := by monoidal
        _ = η_ X Xᘁ ⊗≫ (X ◁ (η_ Y Yᘁ ≫ b ▷ (Yᘁ : C))) ▷ (Xᘁ : C) ⊗≫
            (X ◁ (ε_ Yᘁ (Yᘁ)ᘁ ▷ (Xᘁ : C)) ≫ a ▷ (𝟙_ C ⊗ (Xᘁ : C))) ⊗≫
              ε_ Xᘁ (Xᘁ)ᘁ := by rw [← whisker_exchange]
        _ = _ := by monoidal
    _ = _ := by
      rw [hcentral, ChosenPivotal.leftTrace_formula, ChosenPivotal.leftTrace_formula, ← ha, quantumTraceToDoubleDual, leftQuantumTrace, quantumTraceToDoubleDual, leftQuantumTrace]
      calc
        _ = 𝟙 _ ⊗≫ ((𝟙_ C) ◁ η_ X Xᘁ ≫
            (η_ Y Yᘁ ≫ b ▷ (Yᘁ : C) ≫ ε_ Yᘁ (Yᘁ)ᘁ) ▷ (X ⊗ (Xᘁ : C))) ⊗≫
              a ▷ (Xᘁ : C) ⊗≫ ε_ Xᘁ (Xᘁ)ᘁ := by monoidal
        _ = 𝟙 _ ⊗≫ ((η_ Y Yᘁ ≫ b ▷ (Yᘁ : C) ≫ ε_ Yᘁ (Yᘁ)ᘁ) ▷ 𝟙_ C ≫
            (𝟙_ C) ◁ η_ X Xᘁ) ⊗≫ a ▷ (Xᘁ : C) ⊗≫ ε_ Xᘁ (Xᘁ)ᘁ := by rw [whisker_exchange]
        _ = _ := by monoidal

end CatLib.FusionCategory
