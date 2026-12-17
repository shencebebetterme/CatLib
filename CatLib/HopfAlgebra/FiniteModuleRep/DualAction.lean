/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:30:59 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.Monoidal
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# The contragredient representation

Transposition reverses composition, so a unital algebra antihomomorphism
gives a left action on the ordinary vector-space dual. This construction
works for both the antipode and, when it exists, its inverse.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep

universe u v
variable {k : Type u} {A : Type v} [Field k] [Ring A]

section Algebra
variable [Algebra k A] (X : FiniteModuleRep k A) (s : A →ₗ[k] A)
    (s1 : s 1 = 1) (sm : ∀ a b, s (a * b) = s b * s a)

/-- The contragredient action twisted by a unital algebra antihomomorphism. -/
def dualOf : FiniteModuleRep k A where
  V := ModuleCat.of k (Module.Dual k X.V)
  finite := inferInstanceAs (FiniteDimensional k (Module.Dual k X.V))
  ρ := AlgHom.ofLinearMap (Module.Dual.transpose ∘ₗ X.ρ.toLinearMap ∘ₗ s)
    (by
      change (X.ρ (s 1)).dualMap = _
      rw [s1, map_one]
      rfl)
    (fun a b => by
      change (X.ρ (s (a * b))).dualMap = _
      rw [sm, map_mul]
      rfl)

@[simp] theorem dualOf_ρ_apply (a : A) (φ : Module.Dual k X.V) (x : X.V) :
    (show Module.Dual k X.V from (dualOf X s s1 sm).ρ a φ) x = φ (X.ρ (s a) x) := rfl

end Algebra

variable [HopfAlgebra k A] (X : FiniteModuleRep k A)

/-- The left dual in EGNO's convention, called the right dual in Mathlib. -/
def dual : FiniteModuleRep k A :=
  dualOf X (HopfAlgebra.antipode k) HopfAlgebra.antipode_one HopfAlgebra.antipode_mul_antidistrib

@[simp] theorem dual_ρ_apply (a : A) (φ : Module.Dual k X.V) (x : X.V) :
    (show Module.Dual k X.V from (dual X).ρ a φ) x = φ (X.ρ (HopfAlgebra.antipode k a) x) := rfl

end CatLib.FiniteModuleRep
