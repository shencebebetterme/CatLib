/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 15:58:02 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Finite.Free
public import CatLib.CategoryTheory.Abelian.Kelly.Sketch.Abelian
public import CatLib.CategoryTheory.Abelian.Kelly.Sketch.Generators
public import Mathlib.CategoryTheory.Abelian.Transfer
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.EpiMono


/-! # The ambient abelian category for the free completion
-/

@[expose] public section
noncomputable section
namespace CatLib.Kelly.Finite
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w
open Sketch

variable (k : Type u) [CommRing k]
  (X : Type u) [SmallCategory X] [Preadditive X] [Linear k X]
  {E : Type v} [Category.{u} E] [Preadditive E] [Linear k E] [HasFiniteColimits E]

/-- All additive linear presheaves, viewed as models of the empty theory. -/
abbrev Ambient := Models k (empty X)

abbrev represent := free k (empty X)
abbrev fp := generated k (empty X)

instance : (models k (empty X)).ι.IsEquivalence where
  essSurj := ⟨fun H => ⟨⟨H,(models_iff k _ _).mpr (fun i => nomatch i)⟩,⟨Iso.refl _⟩⟩⟩

instance : Abelian (Ambient k X) :=
  have : HasFiniteProducts (Ambient k X) :=
    ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence (models k (empty X)).ι⟩
  abelianOfEquivalence (models k (empty X)).ι

instance : (represent k X).Full :=
  have := (gen_iff k (empty X)).mpr (fun i => nomatch i) |>.1
  inferInstanceAs (gen k (empty X) ⋙ (generated k (empty X)).ι).Full

instance : (represent k X).Faithful :=
  have := (gen_iff k (empty X)).mpr (fun i => nomatch i) |>.2
  inferInstanceAs (gen k (empty X) ⋙ (generated k (empty X)).ι).Faithful

variable {k X}

theorem rep_ext {M N : Ambient k X} {f g : M ⟶ N}
    (h : ∀ A, ∀ a : (represent k X).obj A ⟶ M, a ≫ f = a ≫ g) : f = g := by
  apply (strong k (empty X)).isSeparating
  rintro _ ⟨A⟩ a
  exact h A a

instance projective (A : X) : Projective ((represent k X).obj A) where
  factors {M N} f g _ := by
    let U := (models k (empty X)).ι ⋙ (additiveLinear k X).ι ⋙ (evaluation _ _).obj (op A)
    have : Epi (U.map g) := by infer_instance
    obtain ⟨a,ha⟩ := (ModuleCat.epi_iff_surjective _).mp this (point k (empty X) A N f)
    obtain ⟨b,rfl⟩ := (point k (empty X) A M).surjective a
    exact ⟨b,(point k (empty X) A N).injective ((point_right k (empty X) g b).trans ha)⟩

end CatLib.Kelly.Finite
