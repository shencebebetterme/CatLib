/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.MonoidalDual
/-
Tensor inverses among finite-dimensional vector spaces and group representations.
-/
public import CatLib.CategoryTheory.Monoidal.InvertibleClasses
public import CatLib.TensorCategory.Vec
public import Mathlib.RepresentationTheory.FDRep

@[expose] public section
/-! # Tensor inverses of vector spaces and of representations -/

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory Module

universe v u

variable {k : Type u} [Field k]

section FDRep

variable {G : Type v} [Group G]

/-- The functor forgetting the action of a group on a finite-dimensional representation
reflects isomorphisms. -/
theorem fdRep_forget_reflectsIsomorphisms :
    (Action.forget (FGModuleCat.{u} k) G).ReflectsIsomorphisms :=
  ⟨fun f h => by
    have : IsIso f.hom := h
    exact Action.isIso_of_hom_isIso f⟩

/-- A one-dimensional representation of a group is a simple object of the category of
finite-dimensional representations. -/
theorem fdRep_simple_of_finrank_eq_one {V : FDRep k G} (h : finrank k V = 1) : Simple V := by
  have := fdRep_forget_reflectsIsomorphisms (k := k) (G := G)
  have : Simple ((Action.forget (FGModuleCat.{u} k) G).obj V) :=
    fgModuleCat_simple_of_finrank_eq_one h
  exact Functor.simple_of_simple_obj (Action.forget (FGModuleCat.{u} k) G) V

end FDRep

end CatLib.TensorCategory
