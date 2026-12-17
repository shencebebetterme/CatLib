/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 17:43:01 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.ModuleCategory
public import CatLib.TensorCategory.Module.FiniteModules

/-! # Carrier dimensions of algebra modules

An arbitrary algebra in a split fusion category defines a module
dimension function on `C_A` via the forgetful functor. This construction
does not require the category of right modules to be monoidal.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open scoped MonoidalLeftAction Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

namespace RightModules
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    (A : C) [MonObj A]
local notation "U" => Monad.forget (rightModuleMonad A)

/-- The carrier dimension `d M = fusionFPDim k M.A` is additive, positive on
simples and satisfies `d (X ⊙ₗ M) = fusionFPDim k X * d M`. -/
theorem carrier_isModuleFPDimension :
    IsModuleFPDimension (C := C) k (fun N : RightModules A => fusionFPDim k N.A) := {
  simple_pos i := fusionFPDim_pos_of_nonzero k _ (by
    intro z
    apply id_nonzero i.rep
    apply (U).map_injective
    rw [(U).map_id, (U).map_zero]
    exact (IsZero.iff_id_eq_zero _).mp z)
  sum e := fusionFPDim_of_decomposition k ((U).mapIso e ≪≫ (U).mapBiproduct _)
  action X N := fusionFPDim_tensor k X N.A }
end RightModules
end CatLib
