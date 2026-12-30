/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.FusionCategory.LagrangianMorphisms
public import CatLib.FusionCategory.Dimension.LocalGlobal
/-
The dimension of the category of local modules.
-/
public import CatLib.TensorCategory.FPdimCatLowerBound
public import CatLib.TensorCategory.Deligne.FPDimension
public import CatLib.FusionCategory.Witt.LagrangianCenter

@[expose] public section
open CatLib
/-!
# The dimension of the category of local modules

The Frobenius–Perron dimension of the category of local modules over a condensable algebra, from
that of the category and of the algebra.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Semisimple MonObj
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u u₁ u₂ u₃

namespace CatLib.LocalModules

open CatLib.TensorCategory

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]

set_option backward.isDefEq.respectTransparency false

/-- The dimension of the local modules over an algebra of dimension `d` is that of the category
divided by `d ^ 2`. -/
theorem globalFPDim_mul_sq {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [AdmitsFusion k C] {A : C} [MonObj A] [IsCommMonObj A] [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
    (hC : HasTrivialMugerCenter C) (hA : IsConnectedEtaleAlgebraObject k A) :
    fusionGlobalFPDim (C := LocalModules A) k * FPdim A ^ 2 = fusionGlobalFPDim (C := C) k := by
  let _ := AdmitsMultitensor.rigidCategory k C
  let _ := AdmitsFusion.withDuals k C
  let _ := Abelian.hasFiniteBiproducts (C := C)
  have nz := (fusionFPDim_pos_of_nonzero k A hA.not_isZero).ne'
  exact (eq_div_iff (pow_ne_zero 2 nz)).mp
    (globalFPDim k A hA (hasTrivialMugerCenter_iff_isMugerNondegenerate.mp hC))

end CatLib.LocalModules
