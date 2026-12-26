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

@[expose] public section
namespace CatLib
open CategoryTheory Limits
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C D : Type*} [Category* C] [Category* D]

/-- Dominance by subobjects, as required in Definition 2.2. -/
def DominantBySubobjects (F : C ⥤ D) : Prop := ∀ Y, ∃ X, ∃ i : Y ⟶ F.obj X, Mono i

theorem DominantBySubobjects.dominant {F : C ⥤ D} (h : DominantBySubobjects F) :
    IsDominant F := by
  intro Y
  obtain ⟨X,i,m⟩ := h Y
  exact ⟨X,Y,i,𝟙 _,m,inferInstance⟩

/- The two tests on simples adapt the dominance and surjectivity conditions
of quantum-topology 4934c65, Copyright 2026 Anthropic PBC, Apache-2.0. -/

section
variable [HasZeroMorphisms D]

/-- Every target simple embeds in a functor value. -/
def DominantBySimpleSubobjects (F : C ⥤ D) : Prop :=
  ∀ S : D, Simple S → ∃ (X : C) (i : S ⟶ F.obj X), Mono i

/-- Every target simple is a quotient of a subobject of a functor value. -/
def DominantBySimpleSubquotients (F : C ⥤ D) : Prop :=
  ∀ S : D, Simple S → subquotientImage F S

theorem DominantBySubobjects.simples {F : C ⥤ D} (h : DominantBySubobjects F) :
    DominantBySimpleSubobjects F := fun S _ => h S

theorem IsDominant.simpleSubquotients {F : C ⥤ D} (h : IsDominant F) :
    DominantBySimpleSubquotients F := fun S _ => h S

theorem DominantBySimpleSubobjects.subquotients {F : C ⥤ D}
    (h : DominantBySimpleSubobjects F) : DominantBySimpleSubquotients F := by
  intro S hs
  obtain ⟨X, i, hi⟩ := h S hs
  exact ⟨X, S, i, 𝟙 _, hi, inferInstance⟩

end

variable [Abelian D]

/-- The two tests on simple objects agree if epimorphisms split in the target. -/
theorem dominantBySimpleSubquotients_iff (F : C ⥤ D)
    (ss : ∀ Y : D, IsFiniteSemisimple Y) :
    DominantBySimpleSubquotients F ↔ DominantBySimpleSubobjects F := by
  refine ⟨fun h S hS => ?_, DominantBySimpleSubobjects.subquotients⟩
  obtain ⟨X, Y, i, p, hi, hp⟩ := h S hS
  have := (ss Y).isSplitEpi p
  exact ⟨X, section_ p ≫ i, inferInstance⟩

variable [Abelian C]

/-- A finite sum of simple subobjects is a subobject of the image of
the corresponding sum, even if the source is not semisimple. -/
theorem exists_mono_of_simples (F : C ⥤ D) [F.Additive]
    (hs : DominantBySimpleSubobjects F)
    {Y : D} (hY : IsFiniteSemisimple Y) :
    ∃ (X : C) (i : Y ⟶ F.obj X), Mono i := by
  obtain ⟨n, V, hV, ⟨e⟩⟩ := hY
  choose X i hi using fun j => hs (V j) (hV j)
  refine ⟨⨁ X, e.hom ≫ biproduct.map i ≫ (F.mapBiproduct X).inv, ?_⟩
  infer_instance

/-- In a semisimple target, it suffices to test dominance by subobjects
on the simple objects. -/
theorem dominantBySubobjects_iff_simples (F : C ⥤ D) [F.Additive]
    (ss : ∀ Y : D, IsFiniteSemisimple Y) :
    DominantBySubobjects F ↔ DominantBySimpleSubobjects F :=
  ⟨DominantBySubobjects.simples, fun h Y => exists_mono_of_simples F h (ss Y)⟩

/-- In a semisimple target the subquotient condition on every object
reduces to an embedding condition on simples. -/
theorem isDominant_iff_simples (F : C ⥤ D) [F.Additive]
    (ss : ∀ Y : D, IsFiniteSemisimple Y) :
    IsDominant F ↔ DominantBySimpleSubobjects F :=
  ⟨fun h => (dominantBySimpleSubquotients_iff F ss).mp h.simpleSubquotients,
    fun h => ((dominantBySubobjects_iff_simples F ss).mpr h).dominant⟩

theorem isDominant_iff_simpleSubquotients (F : C ⥤ D) [F.Additive]
    (ss : ∀ Y : D, IsFiniteSemisimple Y) :
    IsDominant F ↔ DominantBySimpleSubquotients F :=
  (isDominant_iff_simples F ss).trans (dominantBySimpleSubquotients_iff F ss).symm

end CatLib
