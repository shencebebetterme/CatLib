/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:47:05 +08:00
-/
module

public import CatLib.TensorCategory.Center.InductionDimension
public import CatLib.TensorCategory.Center.DimensionEquivalence

/-!
# Dimensions of the Drinfeld center and the dual category (EGNO 7.16.6–7)

The right adjoint formula and Proposition 7.16.5(ii) compute the dimension
of the same object in two ways. Positivity then lets us recover the dimension
of a finite tensor category from that of its center. No semisimplicity or
characteristic-zero hypothesis is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory MonoidalCategory FiniteTensorCategory
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k]

namespace CentralEnd

/-- EGNO Theorem 7.16.6. The FP dimension of the Drinfeld center is the
square of the FP dimension of the original finite tensor category. -/
theorem globalFPDim_center (C : Type*) [Category* C] [FiniteTensorCategory k C] :
    letI := finiteTensor k C
    globalFPDim k (Center C) = globalFPDim k C ^ 2 := by
  let := finiteTensor k C
  let adj := (finiteAdjunction k C).2
  have eq := (fpDim_induction_unit_ratio k adj).symm.trans (fpDim_induction_unit k adj)
  rw [pow_two]
  exact (div_eq_iff (QuasiTensorStructure.global_dimension_pos (D := C) k).ne').mp eq

variable {C D : Type*} [Category* C] [Category* D]
    [FiniteTensorCategory k C] [FiniteTensorCategory k D]

/-- Equality of center dimensions already implies equality of the base dimensions. -/
theorem globalFPDim_eq_of_center_eq
    (h : letI := finiteTensor k C
         letI := finiteTensor k D
         globalFPDim k (Center C) = globalFPDim k (Center D)) :
    globalFPDim k C = globalFPDim k D := by
  let := finiteTensor k C
  let := finiteTensor k D
  apply (sq_eq_sq₀ (QuasiTensorStructure.global_dimension_pos (D := C) k).le
    (QuasiTensorStructure.global_dimension_pos (D := D) k).le).mp
  exact (globalFPDim_center k C).symm.trans (h.trans (globalFPDim_center k D))

/-- A linear tensor equivalence of centers suffices, regardless of its effect on braidings. -/
theorem globalFPDim_of_center_equivalence (e : Center C ≌ Center D)
    [e.functor.Monoidal] [e.functor.Additive] [e.functor.Linear k] :
    globalFPDim k C = globalFPDim k D := by
  let := finiteTensor k C
  let := finiteTensor k D
  exact globalFPDim_eq_of_center_eq k (globalFPDim_equivalence k e)

end CentralEnd

universe u v w
variable {C : Type u} [Category.{v} C] [FiniteTensorCategory k C]
    {M : Type w} [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [Nonempty (SimpleClass M)]

/-- EGNO Corollary 7.16.7. Dualizing with respect to a nonzero exact
indecomposable module category preserves global Frobenius–Perron dimension.
The nonzero condition excludes the empty set of simple classes, since the
no-product-decomposition predicate alone also holds for the zero category. -/
theorem DualModuleCategory.globalFPDim_of_exact (h : IsExactModuleAction C M)
    (hi : IsIndecomposableModuleCategory k C M) :
    letI := finiteTensorOfIndecomposable k h hi
    globalFPDim k C = globalFPDim k (DualModuleCategory C M k) := by
  let := finiteTensorOfIndecomposable k h hi
  exact CentralEnd.globalFPDim_eq_of_center_eq k (globalFPDim_center_of_exact k h hi)

end CatLib
