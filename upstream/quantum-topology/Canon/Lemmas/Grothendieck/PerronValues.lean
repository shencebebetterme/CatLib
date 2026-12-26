/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Lemmas.Grothendieck.SimpleSpan
public import Canon.Lemmas.TensorCat.FDRep
public import Canon.Lemmas.TensorCat.Functor
public import Canon.Lemmas.TensorCat.SimpleClassSum
public import Mathlib.Algebra.Group.Int.Units
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.ObjectProperty.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Tactic.LinearCombination

@[expose] public section

section

/-! # Values of the largest eigenvalue of multiplication by a class -/

open scoped TensorProduct

namespace ZPlusRingB

variable {A : Type*} [Ring A]

/-- The largest non-negative real eigenvalue of left multiplication is non-negative. -/
theorem perronEigenvalue_nonneg (x : A) : 0 ≤ perronEigenvalue x :=
  Real.sSup_nonneg fun _ hr => hr.1

/-- Left multiplication by `0` has no positive eigenvalue: its largest non-negative eigenvalue
is `0`. -/
theorem perronEigenvalue_zero : perronEigenvalue (0 : A) = 0 := by
  refine le_antisymm ?_ (perronEigenvalue_nonneg 0)
  refine Real.sSup_le (fun r hr => ?_) le_rfl
  obtain ⟨v, hv⟩ := hr.2.exists_hasEigenvector
  have h1 : (LinearMap.mul ℤ A 0).baseChange ℝ = 0 := by
    rw [map_zero, LinearMap.baseChange_zero]
  have h2 : (0 : ℝ ⊗[ℤ] A) = r • v := by
    have := Module.End.mem_eigenspace_iff.mp hv.1
    rwa [h1, LinearMap.zero_apply] at this
  rcases smul_eq_zero.mp h2.symm with h3 | h3
  · exact h3.le
  · exact absurd h3 hv.2

end ZPlusRingB

namespace TensorCat

namespace GrothendieckRing

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module ZPlusRingB

universe w v u

section ZeroMorphisms

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [MonoidalCategory C]

/-- Isomorphic objects have classes with the same largest eigenvalue. -/
theorem perronEigenvalue_mk_eq_of_iso {X Y : C} (e : X ≅ Y) :
    perronEigenvalue (mk X : GrothendieckRing C) = perronEigenvalue (mk Y) := by
  rw [mk_eq_of_iso e]

/-- The class of a zero object has largest eigenvalue `0`. -/
theorem perronEigenvalue_mk_of_isZero {X : C} (h : IsZero X) :
    perronEigenvalue (mk X : GrothendieckRing C) = 0 := by
  rw [mk_eq_zero_of_isZero h, perronEigenvalue_zero]

end ZeroMorphisms

end GrothendieckRing

end TensorCat

end
