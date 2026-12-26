/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Bimodule.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.RingTheory.Noetherian.Basic

@[expose] public section
/-! # Morphisms of bimodules and the endomorphisms of the unit bimodule -/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

attribute [local instance] Bimod.homZero Bimod.homAdd Bimod.homNeg Bimod.homSub Bimod.homNSMul
  Bimod.homZSMul Bimod.bimodAddCommGroup Bimod.bimodPreadditive Bimod.homSMul Bimod.bimodLinear

namespace CatLib.TensorCategory

variable (k : Type w) [Field k]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A B : Mon C}

/-- Spaces of bimodule maps are finite dimensional when those of the underlying objects
are. -/
theorem Bimod.finite_hom [Preadditive C] [MonoidalPreadditive C] [Linear k C]
    [MonoidalLinear k C] (M N : Bimod A B) [Module.Finite k (M.X ⟶ N.X)] :
    Module.Finite k (M ⟶ N) :=
  Module.Finite.of_injective
    ({ toFun := fun f => f.hom
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : (M ⟶ N) →ₗ[k] (M.X ⟶ N.X))
    (_root_.Bimod.hom_injective M N)

end CatLib.TensorCategory
