/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Finite-dimensional vector spaces: the facts behind their being a fusion category.
-/
public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.CategoryTheory.Simple
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
/-! # Finite-dimensional vector spaces as a category -/

namespace CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

universe u

variable {k : Type u} [Field k]

section Morphisms

/-- A morphism of finite-dimensional vector spaces is a monomorphism exactly when its linear
map is injective. -/
theorem fgModuleCat_mono_iff_injective {V W : FGModuleCat.{u} k} (f : V ⟶ W) :
    Mono f ↔ Function.Injective f.hom.hom := by
  rw [← ModuleCat.mono_iff_injective]
  constructor
  · intro h
    exact (forget₂ (FGModuleCat k) (ModuleCat.{u} k)).map_mono f
  · intro h
    exact (forget₂ (FGModuleCat k) (ModuleCat.{u} k)).mono_of_mono_map h

/-- A morphism of finite-dimensional vector spaces is an isomorphism exactly when its linear
map is bijective. -/
theorem fgModuleCat_isIso_iff_bijective {V W : FGModuleCat.{u} k} (f : V ⟶ W) :
    IsIso f ↔ Function.Bijective f.hom.hom := by
  constructor
  · intro h
    exact (FGModuleCat.isoToLinearEquiv (asIso f)).bijective
  · intro h
    have : f = (LinearEquiv.ofBijective f.hom.hom h).toFGModuleCatIso.hom := by
      ext x
      rfl
    rw [this]
    infer_instance

/-- A morphism of finite-dimensional vector spaces is zero exactly when its linear map is. -/
theorem fgModuleCat_hom_eq_zero_iff {V W : FGModuleCat.{u} k} (f : V ⟶ W) :
    f = 0 ↔ f.hom.hom = 0 := by
  constructor
  · rintro rfl
    rfl
  · intro h
    ext x
    rw [h]
    rfl

end Morphisms

section Simple

/-- A one-dimensional vector space is a simple object of the category of finite-dimensional
vector spaces. -/
theorem fgModuleCat_simple_of_finrank_eq_one {V : FGModuleCat.{u} k} (h : finrank k V = 1) :
    Simple V := by
  refine ⟨fun {Y} f hf => ?_⟩
  rw [fgModuleCat_isIso_iff_bijective, Ne, fgModuleCat_hom_eq_zero_iff]
  have hinj := (fgModuleCat_mono_iff_injective f).1 hf
  constructor
  · intro hb h0
    have h1 : finrank k Y = 1 := (LinearEquiv.finrank_eq (LinearEquiv.ofBijective _ hb)).trans h
    have hY : finrank k Y = 0 := by
      rw [finrank_zero_iff]
      refine ⟨fun x y => hinj ?_⟩
      rw [h0]
      rfl
    exact one_ne_zero (h1.symm.trans hY)
  · intro h0
    refine ⟨hinj, ?_⟩
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    have h1 : finrank k (LinearMap.range f.hom.hom) ≤ 1 := h ▸ Submodule.finrank_le _
    have h2 : finrank k (LinearMap.range f.hom.hom) ≠ 0 := by
      intro h3
      apply h0
      rw [Submodule.finrank_eq_zero] at h3
      exact LinearMap.range_eq_bot.1 h3
    exact (le_antisymm h1 (Nat.one_le_iff_ne_zero.2 h2)).trans h.symm

end Simple

end CatLib.TensorCategory
