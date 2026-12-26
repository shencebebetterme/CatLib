/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Lemmas.TensorCat.EndScalar
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.Trace

@[expose] public section
/-! # Families of objects that split a linear category -/

universe w v u

namespace CategoryTheory

open scoped TensorProduct

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

section ScalarEnd

/-- An object whose identity is not zero and all of whose endomorphisms are scalar multiples of
the identity has the scalars as its endomorphisms. -/
theorem bijective_algebraMap_end_of_forall_exists_smul {X : C} (h0 : 𝟙 X ≠ 0)
    (hs : ∀ f : X ⟶ X, ∃ a : k, a • 𝟙 X = f) : Function.Bijective (algebraMap k (End X)) := by
  refine ⟨fun a b hab => ?_, fun f => ?_⟩
  · replace hab := congrArg End.asHom hab
    rw [TensorCat.algebraMap_end_apply, TensorCat.algebraMap_end_apply] at hab
    exact TensorCat.smul_id_injective k h0 hab
  · obtain ⟨a, ha⟩ := hs f.asHom
    exact ⟨a, by apply End.ext; rw [TensorCat.algebraMap_end_apply]; exact ha⟩

/-- The endomorphisms of an object are the scalars exactly when they form a space of
dimension one. -/
theorem bijective_algebraMap_end_iff_finrank (X : C) :
    Function.Bijective (algebraMap k (End X)) ↔ Module.finrank k (X ⟶ X) = 1 := by
  constructor
  · intro h
    refine (finrank_eq_one_iff_of_nonzero' (𝟙 X)
      (TensorCat.id_ne_zero_of_bijective_algebraMap h)).mpr fun f => ?_
    exact TensorCat.exists_smul_id_eq h f
  · intro h
    have h0 : 𝟙 X ≠ 0 := by
      intro h0
      have hsub : ∀ f : X ⟶ X, f = 0 := fun f => by
        rw [← Category.comp_id f, h0, Limits.comp_zero]
      have : Subsingleton (X ⟶ X) := ⟨fun f g => by rw [hsub f, hsub g]⟩
      rw [Module.finrank_zero_of_subsingleton] at h
      exact zero_ne_one h
    exact bijective_algebraMap_end_of_forall_exists_smul h0
      ((finrank_eq_one_iff_of_nonzero' (𝟙 X) h0).mp h)

end ScalarEnd

end CategoryTheory
