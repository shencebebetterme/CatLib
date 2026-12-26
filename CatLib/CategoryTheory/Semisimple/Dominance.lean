/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 15:39:58 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.SimpleQuotients
public import CatLib.CategoryTheory.Abelian.Subquotients
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-! # Detecting dominance on simple objects

An additive functor with semisimple target is dominant exactly when
each simple embeds in its image. No tensor structure is required.
-/

public section
namespace CatLib
open CategoryTheory Limits
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

/-- A finite sum of simple subobjects is a subobject of the image of
the corresponding sum, even if the source is not semisimple. -/
theorem exists_mono_of_simples (F : C ⥤ D) [F.Additive]
    (hs : ∀ S : D, Simple S → ∃ (X : C) (i : S ⟶ F.obj X), Mono i)
    {Y : D} (hY : IsFiniteSemisimple Y) :
    ∃ (X : C) (i : Y ⟶ F.obj X), Mono i := by
  obtain ⟨n, V, hV, ⟨e⟩⟩ := hY
  choose X i hi using fun j => hs (V j) (hV j)
  refine ⟨⨁ X, e.hom ≫ biproduct.map i ≫ (F.mapBiproduct X).inv, ?_⟩
  infer_instance

/-- In a semisimple target the subquotient condition on every object
reduces to an embedding condition on simples. -/
theorem isDominant_iff_simples (F : C ⥤ D) [F.Additive]
    (ss : ∀ Y : D, IsFiniteSemisimple Y) :
    IsDominant F ↔ ∀ S : D, Simple S → ∃ (X : C) (i : S ⟶ F.obj X), Mono i := by
  constructor
  · intro h S hS
    obtain ⟨X, Y, i, p, hi, hp⟩ := h S
    have := (ss Y).isSplitEpi p
    exact ⟨X, section_ p ≫ i, inferInstance⟩
  · intro h Y
    obtain ⟨X, i, hi⟩ := exists_mono_of_simples F h (ss Y)
    exact ⟨X, Y, i, 𝟙 _, hi, inferInstance⟩

end CatLib
