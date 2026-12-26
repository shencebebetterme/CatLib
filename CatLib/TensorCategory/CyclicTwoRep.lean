/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Finite-dimensional representations of the group of order two: enough projectives over any
field, and failure of semisimplicity in characteristic two.
-/
public import CatLib.TensorCategory.Vec
public import Mathlib.CategoryTheory.Action.Limits
public import Mathlib.CategoryTheory.Action.Monoidal
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RepresentationTheory.FDRep

@[expose] public section
/-! # Representations of the group of order two -/

namespace CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u

section General

variable {k : Type u} [Field k] {G : Type v} [Monoid G]

variable (k G)

/-- The endomorphisms of the trivial representation on `k` are the scalars. -/
theorem fdRep_unit_end_bijective :
    Function.Bijective (algebraMap k (End (𝟙_ (FDRep k G)))) := by
  have hval : ∀ c : k,
      ((algebraMap k (End (𝟙_ (FDRep k G))) c).asHom.hom.hom.hom : k →ₗ[k] k) 1 = c := by
    intro c
    rw [Algebra.algebraMap_eq_smul_one]
    show c • (1 : k) = c
    simp
  constructor
  · intro a b h
    rw [← hval a, ← hval b, h]
  · intro f
    refine ⟨(f.asHom.hom.hom.hom : k →ₗ[k] k) (1 : k), ?_⟩
    apply End.ext
    apply Action.Hom.ext
    apply FGModuleCat.hom_ext
    refine LinearMap.ext_ring ?_
    exact hval _

variable {k G}

end General

end CatLib.TensorCategory
