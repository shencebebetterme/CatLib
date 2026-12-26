/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Lemmas.TensorCat.CStar.Defs
public import Canon.Lemmas.TensorCat.EndScalar
public import Canon.Lemmas.TensorCat.SimpleClass
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.CategoryTheory.Retract

@[expose] public section
/-! # C*-categories: the Hermitian form on the morphisms out of a simple object -/

universe v u v₂ u₂

open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped ComplexOrder

namespace TensorCat

open DaggerCategory

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D] [IsLocallyFinite ℂ D]
  [DaggerCategory D]

omit [DaggerCategory D] in
/-- The endomorphisms of a simple object of a locally finite `ℂ`-linear category are the
scalars. -/
theorem bijective_algebraMap_end_of_simple' (S : D) [Simple S] :
    Function.Bijective (algebraMap ℂ (End S)) :=
  IsLocallyFinite.bijective_algebraMap_end ℂ S

/-- For morphisms out of a simple object, `u ≫ v†` is the multiple of the identity by
`daggerInner u v`. -/
theorem comp_dagger_eq_daggerInner_smul {S Y : D} [Simple S] (u v : S ⟶ Y) :
    u ≫ dagger v = daggerInner u v • 𝟙 S :=
  (endScalar_smul_id_eq (bijective_algebraMap_end_of_simple' S) (u ≫ dagger v)).symm

/-- The form is additive in its second variable. -/
theorem daggerInner_add_right {S Y : D} [Simple S] (u v v' : S ⟶ Y) :
    daggerInner u (v + v') = daggerInner u v + daggerInner u v' := by
  unfold daggerInner
  rw [map_add, Preadditive.comp_add, endScalar_add (bijective_algebraMap_end_of_simple' S)]

/-- The form is conjugate-linear in its second variable. -/
theorem daggerInner_smul_right {S Y : D} [Simple S] (c : ℂ) (u v : S ⟶ Y) :
    daggerInner u (c • v) = starRingEnd ℂ c * daggerInner u v := by
  unfold daggerInner
  rw [dagger_smul, Linear.comp_smul, endScalar_smul (bijective_algebraMap_end_of_simple' S)]

/-- The form is Hermitian. -/
theorem conj_daggerInner {S Y : D} [Simple S] (u v : S ⟶ Y) :
    starRingEnd ℂ (daggerInner u v) = daggerInner v u := by
  have h : (starRingEnd ℂ (daggerInner u v)) • 𝟙 S = daggerInner v u • 𝟙 S := by
    rw [← comp_dagger_eq_daggerInner_smul v u, ← dagger_id S, ← dagger_smul,
      ← comp_dagger_eq_daggerInner_smul u v, dagger_comp, dagger_dagger]
  exact smul_id_injective ℂ (id_nonzero S) h

omit [IsLocallyFinite ℂ D] in
/-- Composition with `x` is adjoint to composition with `x†`. -/
theorem daggerInner_comp_left {S Y Z : D} (u : S ⟶ Y) (x : Y ⟶ Z) (v : S ⟶ Z) :
    daggerInner (u ≫ x) v = daggerInner u (v ≫ dagger x) := by
  unfold daggerInner
  rw [dagger_comp, dagger_dagger, Category.assoc]

end TensorCat
