/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:18:00 +08:00
-/
module

public import CatLib.TensorCategory.Module.Hochschild
public import Mathlib.CategoryTheory.Monoidal.Internal.Module

/-! # Hochschild cochains with trivial coefficients

An augmentation turns the ground ring into a bimodule. The internal
Hochschild differential in modules then acts on the full linear duals
of the ordinary tensor powers of the algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.AugmentedHochschild
open CategoryTheory MonoidalCategory MonObj Module TensorProduct
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u
variable (k H : Type u) [CommRing k] [Ring H] [Algebra k H]

/-- An ordinary algebra as a monoid object in modules. -/
abbrev algebraObject : Mon (ModuleCat.{u} k) :=
  (ModuleCat.MonModuleEquivalenceAlgebra.inverse (R := k)).obj (AlgCat.of k H)

variable (ε : H →ₐ[k] k)

/-- Both actions on the coefficient bimodule are induced by the augmentation. -/
def trivialBimodule : Bimod (algebraObject k H) (algebraObject k H) where
  X := ModuleCat.of k k
  actLeft := ModuleCat.ofHom ((TensorProduct.lid k k).toLinearMap.comp (ε.toLinearMap.rTensor k))
  actRight := ModuleCat.ofHom ((TensorProduct.rid k k).toLinearMap.comp (ε.toLinearMap.lTensor k))
  one_actLeft := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext' (M := k) (N := k)
    intro x y
    change ε (algebraMap k H x) * y = x * y
    exact congrArg (· * _) (ε.commutes _)
  actRight_one := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext' (M := k) (N := k)
    intro x y
    change ε (algebraMap k H y) * x = y * x
    exact congrArg (· * _) (ε.commutes _)
  left_assoc := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext_threefold (M := H) (N := H) (P := k)
    intro x y z
    change ε (x*y) * z = ε x * (ε y * z)
    rw [map_mul, _root_.mul_assoc]
  right_assoc := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext_threefold' (M := k) (N := H) (P := H)
    intro x y z
    change ε (y*z) * x = ε z * (ε y * x)
    rw [map_mul, mul_comm (ε y) (ε z), _root_.mul_assoc]
  middle_assoc := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext_threefold (M := H) (N := k) (P := H)
    intro x y z
    change ε z * (ε x * y) = ε x * (ε z * y)
    rw [mul_left_comm]

/-- The standard Hochschild complex for an augmented algebra with ground-ring coefficients. -/
abbrev complex := InternalHochschild.complex (algebraObject k H) k (trivialBimodule k H ε)

/-- Identify a Hochschild cochain with its underlying linear form. -/
def functional (n : ℕ) : (complex k H ε).X n ≃ₗ[k]
    Dual k (tensorPowerObject (C := ModuleCat k) (ModuleCat.of k H) n) :=
  ModuleCat.homLinearEquiv

end CatLib.AugmentedHochschild
