/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:23:03 +08:00
-/
module

public import CatLib.FusionCategory.Signature.Intrinsic
public import CatLib.FusionCategory.Dimension.PseudoUnitaryProduct

/-! # Pseudo-unitarity and complementary embeddings

The global dimensions of two complementary factors multiply to the ambient
dimension for ordinary products and twice the ambient dimension over
super vector spaces. Both products detect pseudo-unitarity of both inputs.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter TensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

theorem Signature.intrinsic_eq_globalDim (C : Type*) [Category* C] [BraidedFusionCategory ℂ C] :
    intrinsic C = globalDim ℂ C :=
  (FusionCategory.intrinsicDim_eq ℂ C (fun i => drinfeldIso i.rep)).symm

theorem Witt.Product.pseudoUnitary_iff {X Y Z : Witt.Model ℂ} (p : Witt.Product X Y Z) :
    IsPseudoUnitary Z.C ↔ IsPseudoUnitary X.C ∧ IsPseudoUnitary Y.C := by
  apply pseudoUnitary_iff_scaled_product (r := 1) one_ne_zero
  · simp only [← Signature.intrinsic_eq_globalDim, Signature.intrinsic, Complex.ofReal_one,
      mul_one, p.categoricalDimOfIso_mul (fun i => drinfeldIso i.rep) (fun i => drinfeldIso i.rep)]
  · rw [p.globalFPDim, mul_one]

theorem SuperWitt.Product.pseudoUnitary_iff {X Y Z : SuperWitt.Model ℂ} (p : SuperWitt.Product X Y Z) :
    IsPseudoUnitary Z.C ↔ IsPseudoUnitary X.C ∧ IsPseudoUnitary Y.C := by
  let := SimpleClass.fintype ℂ Z.C
  apply pseudoUnitary_iff_scaled_product (r := 2) (by norm_num) _ p.fpDim
  simpa only [Signature.intrinsic_eq_globalDim, Complex.ofReal_ofNat] using Signature.prod p

end CatLib
