/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:23:37 +08:00
-/
module

public import CatLib.Modular.NormalizedLoops
public import CatLib.TensorCategory.Pivotal.PairedTrace
public import CatLib.FusionCategory.Center.Balancing

/-! # Symmetry of the normalized nonspherical Hopf link on simples -/

@[expose] public section
noncomputable section
namespace CatLib.BraidedFusionTrace
open CategoryTheory MonoidalCategory BraidedCategory CatLib.FusionCenter
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- The canonical tensor comparison of the double dual intertwines the
braiding. This follows from the tensor defect of the Drinfeld isomorphism
because the double braiding commutes with the crossing. -/
theorem doubleDualTensor_braiding (X Y : C) :
    (doubleDualTensor X Y).hom ≫ (doubleDual C).map (β_ X Y).hom =
      (β_ ((Xᘁ : C)ᘁ : C) ((Yᘁ : C)ᘁ : C)).hom ≫ (doubleDualTensor Y X).hom := by
  apply (cancel_epi ((drinfeldIso X).hom ⊗ₘ (drinfeldIso Y).hom)).mp
  rw [← Category.assoc, ← drinfeldIso_tensor, Category.assoc, ← drinfeldIso_natural,
    braiding_naturality_assoc, ← drinfeldIso_tensor]
  simp [doubleBraiding, Category.assoc]

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    [BraidedCategory C] (ψ : 𝟭 C ≅ doubleDual C)

/-- On two simple colors the positive total trace of the linked pair
recovers the normalized S-entry with two positive dimension factors. -/
theorem tensorComparison_link_trace (X Y : C) [Simple X] [Simple Y] :
    quantumDimension k ((doubleBraiding X Y).hom ≫ ((ψ.app X ⊗ᵢ ψ.app Y) ≪≫ doubleDualTensor X Y).hom) =
      rightDim k ψ X * rightDim k ψ Y * normalizedS k ψ X Y := by
  have close : quantumDimension k ((doubleBraiding X Y).hom ≫
      ((ψ.app X ⊗ᵢ ψ.app Y) ≪≫ doubleDualTensor X Y).hom) =
      positiveTrace k ψ (partialTraceRight (η_ Y (Yᘁ)) (bidualCap (ψ.app Y)) (doubleBraiding X Y).hom) := by
    unfold quantumDimension positiveTrace
    apply congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm
    apply End.ext
    exact (tensorLeftClosure (ψ.app X) (ψ.app Y) _).trans (leftQuantumTrace_eq_closure (ψ.app X) _).symm
  rw [close, positiveLoop_simple k ψ X Y, positiveTrace_smul, positiveTrace_id]
  ring

/-- The mixed-trace normalization cancels the asymmetry of the two
closures. No pivotal or spherical structure is needed. -/
theorem normalizedS_comm (X Y : C) [Simple X] [Simple Y] :
    normalizedS k ψ X Y = normalizedS k ψ Y X := by
  let f (X Y : C) := (doubleBraiding X Y).hom ≫ ((ψ.app X ⊗ᵢ ψ.app Y) ≪≫ doubleDualTensor X Y).hom
  have slide : (β_ X Y).hom ≫ f Y X = f X Y ≫ (doubleDual C).map (β_ X Y).hom := by
    dsimp only [f, doubleBraiding, Iso.trans_hom, tensorIso_hom]
    simp only [Category.assoc]
    rw [doubleDualTensor_braiding]
    erw [braiding_naturality_assoc (ψ.hom.app X) (ψ.hom.app Y)]
    rfl
  have e := quantumDimension_conjugate k (β_ X Y) _ _ slide
  change quantumDimension k (f X Y) = quantumDimension k (f Y X) at e
  dsimp only [f] at e
  rw [tensorComparison_link_trace, tensorComparison_link_trace, mul_comm (rightDim k ψ Y) (rightDim k ψ X)] at e
  exact mul_left_cancel₀ (mul_ne_zero (rightDim_ne_zero k ψ X) (rightDim_ne_zero k ψ Y)) e

end CatLib.BraidedFusionTrace
