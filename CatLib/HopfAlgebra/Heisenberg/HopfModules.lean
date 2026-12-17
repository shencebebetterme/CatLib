/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:45:53 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.MatrixMorita
public import CatLib.HopfAlgebra.Heisenberg.Presentation
public import CatLib.HopfAlgebra.Smash.Equivalence

/-! # The fundamental theorem for Hopf modules (EGNO 7.10.7)

With EGNO's conventions a Hopf module is an internal left H*-module
in left H-modules, for the action on H* by right translations.
The smash-product comparison makes the equivalence concrete on vectors.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FiniteModuleRep WithConv
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u v
variable (k : Type u) (H : Type v) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- EGNO 7.10.8. The internal module category for the translation algebra. -/
abbrev HopfModules := LeftActionModules (FiniteModuleRep k H) (dualAlgebra k H)

namespace HopfModules
local notation "W" => Module.Dual k H

/-- Send V to V ⊗ H*, with its commuting vector-space and matrix actions
and the restrictions of the latter along H and H*. -/
def tensorDual : FGModuleCat.{u} k ⥤ HopfModules k H :=
  matrixFunctor k W ⋙ (HeisenbergDouble.presentation k H).toInternal

omit [FiniteDimensional k H] in
/-- The counit is a nonzero vector in the dual. -/
theorem nontrivial_dual : Nontrivial W := by
  refine ⟨Coalgebra.counit (R := k), 0, fun e => ?_⟩
  exact one_ne_zero (α := k) (by simpa using LinearMap.congr_fun e (1 : H))

/-- The comparison functor itself is an equivalence. -/
instance tensorDual_isEquivalence : (tensorDual k H).IsEquivalence := by
  let := nontrivial_dual k H
  unfold tensorDual
  infer_instance

/-- EGNO 7.10.7(i). Every Hopf module is a multiple of H*. -/
def equivalence : FGModuleCat.{u} k ≌ HopfModules k H := (tensorDual k H).asEquivalence

/-- The underlying vector space, allowing H and k to live in different universes. -/
abbrev tensorEquiv (V : FGModuleCat.{u} k) :
    ((tensorDual k H).obj V).A.V ≃ₗ[k] V ⊗[k] W :=
  matrixTensorEquiv k W V

/-- The H-action on pure tensors is right translation in the second factor. -/
theorem action_tmul (V : FGModuleCat.{u} k) (v : V) (φ : W) (h : H) :
    ((tensorDual k H).obj V).A.ρ h ((tensorEquiv k H V).symm (v ⊗ₜ[k] φ)) =
      (tensorEquiv k H V).symm (v ⊗ₜ[k] φ.comp (LinearMap.mulRight k h)) :=
  matrixFunctor_ρ_tmul k W V ((HeisenbergDouble.presentation k H).right h) v φ

/-- The left H*-action on the second factor is convolution. -/
theorem smul_tmul (V : FGModuleCat.{u} k) (v : V) (φ : W) (a : (dualAlgebra k H).V) :
    ((tensorDual k H).obj V).a.hom.hom (a ⊗ₜ[k] (tensorEquiv k H V).symm (v ⊗ₜ[k] φ)) =
      (tensorEquiv k H V).symm (v ⊗ₜ[k] (toConv (dualEquiv k H a) * toConv φ).ofConv) :=
  matrixFunctor_ρ_tmul k W V ((HeisenbergDouble.presentation k H).left a) v φ

/-- A linear map on multiplicity spaces is tensored with the identity of H*. -/
theorem map_tmul {V U : FGModuleCat.{u} k} (f : V ⟶ U) (v : V) (φ : W) :
    ((tensorDual k H).map f).f.hom.hom ((tensorEquiv k H V).symm (v ⊗ₜ[k] φ)) =
      (tensorEquiv k H U).symm (f.hom.hom v ⊗ₜ[k] φ) :=
  matrixFunctor_map_tmul k W f v φ

end HopfModules
end CatLib
