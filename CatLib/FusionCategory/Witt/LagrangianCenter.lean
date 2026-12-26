/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Center.FPdimCatSq
public import CatLib.TensorCategory.Center.Transport
public import CatLib.TensorCategory.Condensation.CenterFactorization
public import CatLib.TensorCategory.EssSurjFPdim
public import CatLib.TensorCategory.RankFiniteness.Transport
public import CatLib.TensorCategory.SmallModel.Laws
public import CatLib.FusionCategory.Witt.CondensationFPdim

@[expose] public section
attribute [local instance] CatLib.FusionCenter.centerRigid
open CatLib
/-! # A category with a Lagrangian algebra is a Drinfeld centre -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace CatLib.TensorCategory

namespace ProjMod

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [AdmitsFusion k C] {A : C} [MonObj A] [IsCommMonObj A]

/-- The dimension of the Drinfeld centre of the category of modules over a condensable algebra
times the square of that of the algebra is the square of the dimension of the category. -/
theorem FPdimCat_drinfeldCenter_mul_FPdim_sq [AdmitsFusion k (ProjMod A)]
    [AdmitsFusion k (Center (ProjMod A))] :
    fusionGlobalFPDim (C := Center (ProjMod A)) k * FPdim A ^ 2 = fusionGlobalFPDim (C := C) k ^ 2 := by
  rw [Center.FPdimCat_eq_sq k, ← mul_pow, FPdimCat_mul_FPdim k]

end ProjMod

end CatLib.TensorCategory
