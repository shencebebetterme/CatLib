/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Finiteness and semisimplicity of the category of finitely generated modules, and the dual
numbers.
-/
public import Canon.Lemmas.TensorCat.FiniteModules.Basic
public import Canon.TensorCat.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.DualNumber
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Small.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.SimpleModule.Basic

@[expose] public section
/-! # Finite and semisimple categories of finitely generated modules -/

open CategoryTheory CategoryTheory.Limits

universe v u w

namespace TensorCat.FiniteModules

section Finite

/-- Over a Noetherian ring, a module of finite length in the sense of Mathlib is an object
of finite length of the category of finitely generated modules. -/
theorem hasFiniteLength_of_isFiniteLength {R : Type u} [Ring R] [IsNoetherianRing R]
    (X : FGModuleCat.{v} R) (h : IsFiniteLength R X) : HasFiniteLength X :=
  induction_of_isFiniteLength HasFiniteLength.zero HasFiniteLength.step X h

variable (k : Type w) [Field k] (A : Type u) [Ring A] [Algebra k A]

/-- The category of finitely generated modules over a finite-dimensional algebra is a
locally finite linear abelian category. -/
theorem isLocallyFinite [Module.Finite k A] : IsLocallyFinite k (FGModuleCat.{v} A) := by
  have hN : IsNoetherianRing A := IsNoetherianRing.of_finite k A
  exact
    { abelian := ⟨inferInstance, rfl⟩
      finite_hom := finite_hom k A
      hasFiniteLength := fun X =>
        hasFiniteLength_of_isFiniteLength X (isFiniteLength_of_fgModuleCat k A X) }

/-- The category of finitely generated modules over a finite-dimensional algebra is a
finite linear abelian category. -/
theorem isFiniteAbelian [Module.Finite k A] [Small.{v} A] :
    IsFiniteAbelian k (FGModuleCat.{v} A) := by
  have hN : IsNoetherianRing A := IsNoetherianRing.of_finite k A
  have hA : IsArtinianRing A := IsArtinianRing.of_finite k A
  exact
    { toIsLocallyFinite := isLocallyFinite k A
      enoughProjectives := enoughProjectives
      finite_simples := finite_simples }

end Finite

section Semisimple

variable {R : Type u} [Ring R]

variable [IsNoetherianRing R]

end Semisimple

section DualNumber

open DualNumber

end DualNumber

end TensorCat.FiniteModules
