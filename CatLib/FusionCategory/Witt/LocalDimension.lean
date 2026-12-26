/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The dimension of the category of local modules.
-/
public import CatLib.TensorCategory.FPdimCatLowerBound
public import CatLib.FusionCategory.Witt.DeligneFPdim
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

section Package

/-- The dimension of the local modules over an algebra of dimension `d` is that of the category
divided by `d ^ 2`. -/
theorem FPdimCat_mul_FPdim_sq {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [AdmitsFusion k C] {A : C} [MonObj A] [IsCommMonObj A] [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] [AdmitsFusion k (LocalModules A)]
    (hC : HasTrivialMugerCenter C) (hA : IsCondensable k A) :
    fusionGlobalFPDim (C := LocalModules A) k * FPdim A ^ 2 = fusionGlobalFPDim (C := C) k := by
  have : IsIdempotentComplete C :=
    SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite (k := k)
  have hP : AdmitsFusion k (ProjMod A) := ProjMod.isFusion k hA
  obtain ⟨hZ, -⟩ := ProjMod.isFusion_drinfeldCenter k hA
  have h := (LocalModules.isDeligneProduct_central_prod_centerLift k hC hA).FPdimCat_eq_mul
  have h2 := ProjMod.FPdimCat_drinfeldCenter_mul_FPdim_sq k (C := C) (A := A)
  rw [h] at h2
  refine mul_left_cancel₀ (ne_of_gt (lt_of_lt_of_le one_pos
    (one_le_FPdimCat_of_isFusion k C))) ?_
  rw [← _root_.mul_assoc, h2, sq]

end Package

end CatLib.LocalModules
