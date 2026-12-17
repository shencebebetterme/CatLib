/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:32:45 +08:00
-/
module

public import CatLib.Modular.NormalizedDualMates
public import CatLib.Modular.NormalizedChoices

/-! # Duals of colors in the nonspherical normalized Hopf link -/

@[expose] public section
noncomputable section
namespace CatLib.BraidedFusionTrace
open CategoryTheory MonoidalCategory CatLib.FusionCenter
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [FusionCategory k C] [BraidedCategory C] (ψ : 𝟭 C ≅ doubleDual C)

/-- Closing the two colors negatively gives their two negative dimensions
times the same normalized Hopf link. -/
theorem tensorComparison_dual_link_trace (X Y : C) [Simple X] [Simple Y] :
    let s := (ψ.app X ⊗ᵢ ψ.app Y) ≪≫ doubleDualTensor X Y
    quantumDimension k ((doubleBraiding X Y).homᘁ ≫ s.invᘁ) =
      leftDim k ψ X * leftDim k ψ Y * normalizedS k ψ X Y := by
  intro s
  have close : quantumDimension k ((doubleBraiding X Y).homᘁ ≫ s.invᘁ) =
      negativeTrace k ψ ((negativeLoop k ψ X).app Y) := by
    unfold quantumDimension negativeTrace
    apply congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm
    apply End.ext
    rw [comp_rightAdjointMate]
    exact (tensorRightClosure (ψ.app X) (ψ.app Y) _).trans (dualQuantumTrace_eq_closure (ψ.app Y) _).symm
  rw [close, negativeLoop_simple, negativeTrace_smul]
  erw [negativeTrace_id k ψ Y]
  ring

/-- Dualizing both colors reverses the tensor order during the identification
of dual objects. The positive closures of the duals are the negative closures
of the original objects, divided by their respective dimensions. -/
theorem normalizedS_dual_dual (X Y : C) [Simple X] [Simple Y] :
    normalizedS k ψ (Xᘁ : C) (Yᘁ : C) = normalizedS k ψ X Y := by
  let := simple_rightDual k X
  let := simple_rightDual k Y
  let x : X ≅ (doubleDual C).obj X := ψ.app X
  let y : Y ≅ (doubleDual C).obj Y := ψ.app Y
  let s := (x ⊗ᵢ y) ≪≫ doubleDualTensor X Y
  let d := ((dualIso y).symm ⊗ᵢ (dualIso x).symm) ≪≫ doubleDualTensor (Yᘁ : C) (Xᘁ : C)
  let e := rightDualTensorIso X Y
  have slide : e.hom ≫ (doubleBraiding (Yᘁ : C) (Xᘁ : C)).hom ≫ d.hom =
      ((doubleBraiding X Y).homᘁ ≫ s.invᘁ) ≫ (doubleDual C).map e.hom := by
    rw [Category.assoc, rightDualTensor_comparison x y]
    exact (rightDualTensor_doubleBraiding_assoc X Y d.hom).symm
  have t := quantumDimension_conjugate k e _ _ slide
  rw [tensorComparison_dual_link_trace k ψ X Y,
    tensorComparison_link_trace_of_iso k ψ (Yᘁ : C) (Xᘁ : C) (dualIso y).symm (dualIso x).symm] at t
  change leftDim k ψ X * leftDim k ψ Y * normalizedS k ψ X Y =
    leftDim k ψ Y * leftDim k ψ X * normalizedS k ψ (Yᘁ : C) (Xᘁ : C) at t
  rw [mul_comm (leftDim k ψ Y) (leftDim k ψ X), normalizedS_comm k ψ (Yᘁ : C) (Xᘁ : C)] at t
  exact mul_left_cancel₀ (mul_ne_zero (leftDim_ne_zero k ψ X) (leftDim_ne_zero k ψ Y)) t.symm

/-- Moving the star from one simple color to the other preserves the
normalized Hopf link, as used in EGNO 8.20.9. -/
theorem normalizedS_rightDual (X Y : C) [Simple X] [Simple Y] :
    normalizedS k ψ (Xᘁ : C) Y = normalizedS k ψ X (Yᘁ : C) := by
  let := simple_rightDual k X
  let := simple_rightDual k Y
  let := simple_rightDual k (Yᘁ : C)
  exact (normalizedS_congr k ψ (Y := Y) (Y' := ((Yᘁ : C)ᘁ : C)) (Iso.refl (Xᘁ : C)) (ψ.app Y : Y ≅ (doubleDual C).obj Y)).trans
    (normalizedS_dual_dual k ψ X (Yᘁ : C))

end CatLib.BraidedFusionTrace
