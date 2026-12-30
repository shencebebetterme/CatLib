/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 00:41:20 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.Fusion
public import CatLib.FusionCategory.Dimension.AlgebraModules
public import CatLib.FusionCategory.ModuleIndecomposable
public import CatLib.FusionCategory.Dimension.RightAdjoint
public import CatLib.TensorCategory.Module.FreeDominant

/-! # FP dimension under condensation

The free module functor is dominant for a connected étale algebra.
The right adjoint scales FP dimensions by the dimension of the
algebra, giving the quotient formula for global dimensions (DMNO, §3.3).
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open scoped MonoidalLeftAction Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

section Connected
variable {k : Type*} [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    [BraidedCategory C] {A : C} [MonObj A]

/-- Connectedness gives a nonzero carrier since dim Hom(𝟙,A) = 1. -/
theorem IsConnectedEtaleAlgebraObject.not_isZero (h : IsConnectedEtaleAlgebraObject k A) :
    ¬ IsZero A := by
  intro z
  let : Subsingleton (𝟙_ C ⟶ A) := ⟨fun f g => z.eq_of_tgt f g⟩
  exact Nat.zero_ne_one ((Module.finrank_zero_of_subsingleton (R := k)).symm.trans h.2)

end Connected

namespace RightModules
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
  [BraidedCategory C] (A : C) [MonObj A] (h : IsConnectedEtaleAlgebraObject k A)
local notation "F" => Monad.free (rightModuleMonad A)
include h

omit [IsAlgClosed k] in
/-- Connectedness makes `A_A` simple and separability makes `C_A`
semisimple. Thus `A_A` generates a single indecomposable component. -/
theorem indecomposable : IsIndecomposableSemisimpleAction (C := C) (M := RightModules A) :=
  indecomposable_of_separable_of_finrank_one k A h.1.2 h.2

/-- The ambient dimension of the carrier satisfies
`FPdim_C(UM) = FPdim_C(A) · FPdim_{C_A}(M)`. -/
theorem fpDim_carrier (M : RightModules A) :
    letI := fusion k A h
    fusionFPDim k M.A = fusionFPDim k A * fusionFPDim k M := by
  let := h.1.1
  let := rigid k A h.1.2
  let := fusion k A h
  exact (free_dominant h.1.2).fusionFPDim_rightAdjoint_unit k
    (rightModuleMonad A).adj M

/-- The category of right modules has `FPdim(C_A) = FPdim(C) / FPdim(A)`. -/
theorem globalFPDim :
    letI := fusion k A h
    fusionGlobalFPDim (C := RightModules A) k = fusionGlobalFPDim (C := C) k / fusionFPDim k A := by
  let := h.1.1
  let := rigid k A h.1.2
  let := fusion k A h
  exact ((free_dominant h.1.2).fusionGlobalFPDim_div_induced k (rightModuleMonad A).adj).symm

end RightModules

/-- A Lagrangian algebra is connected étale and attains the dimension
bound `FPdim_C(A)² = FPdim(C)` in a nondegenerate braided fusion category. -/
def IsLagrangianAlgebra (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] (A : C) [MonObj A] : Prop :=
  IsConnectedEtaleAlgebraObject k A ∧ fusionFPDim k A ^ 2 = fusionGlobalFPDim (C := C) k

/-- A connected étale algebra is Lagrangian exactly when the dimension of its
carrier equals the global FP dimension of its whole category of right modules. -/
theorem isLagrangianAlgebra_iff_module_dimension (k : Type*) [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [FusionCategory k C] [BraidedCategory C] (A : C) [MonObj A]
    (h : IsConnectedEtaleAlgebraObject k A) :
    letI := RightModules.fusion k A h
    IsLagrangianAlgebra k A ↔ fusionGlobalFPDim (C := RightModules A) k = fusionFPDim k A := by
  let := RightModules.fusion k A h
  rw [RightModules.globalFPDim k A h]
  rw [div_eq_iff (fusionFPDim_pos_of_nonzero k A h.not_isZero).ne']
  simp only [IsLagrangianAlgebra, h, true_and, sq, eq_comm]
end CatLib
