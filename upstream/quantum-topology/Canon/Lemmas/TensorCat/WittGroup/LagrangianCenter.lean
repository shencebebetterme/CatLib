/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Lemmas.DrinfeldCenter.FPdimCatSq
public import Canon.Lemmas.DrinfeldCenter.Transport
public import Canon.Lemmas.TensorCat.Condensation.CenterFactorization
public import Canon.Lemmas.TensorCat.EssSurjFPdim
public import Canon.Lemmas.TensorCat.RankFiniteness.Transport
public import Canon.Lemmas.TensorCat.SmallModel
public import Canon.Lemmas.TensorCat.WittGroup.CondensationFPdim

@[expose] public section
/-! # A category with a Lagrangian algebra is a Drinfeld centre -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace TensorCat

namespace ProjMod

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsFusion k C] {A : C} [MonObj A] [IsCommMonObj A]

/-- The dimension of the Drinfeld centre of the category of modules over a condensable algebra
times the square of that of the algebra is the square of the dimension of the category. -/
theorem FPdimCat_drinfeldCenter_mul_FPdim_sq [IsFusion k (ProjMod A)]
    [IsFusion k (DrinfeldCenter (ProjMod A))] :
    FPdimCat k (DrinfeldCenter (ProjMod A)) * FPdim A ^ 2 = FPdimCat k C ^ 2 := by
  rw [DrinfeldCenter.FPdimCat_eq_sq k, ← mul_pow, FPdimCat_mul_FPdim k]

end ProjMod

end TensorCat
