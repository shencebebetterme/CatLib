/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Semisimple.Families
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.ObjectProperty.EpiMono

@[expose] public section
open CatLib
/-!
# Full subcategories of semisimple categories

A full subcategory closed under subobjects of an abelian category has the ambient simple objects
as its simple objects. If the ambient category is semisimple, or has finitely many classes of
simple objects, so has the subcategory.
-/

universe v u

namespace CatLib.FusionCategory

open CategoryTheory Limits ObjectProperty

variable {C : Type u} [Category.{v} C] [Abelian C] (P : ObjectProperty C)
  [P.IsClosedUnderSubobjects] [P.ContainsZero]

/-- An object of a subobject-closed full subcategory is simple there exactly when it is simple. -/
theorem simple_fullSubcategory_iff {X : P.FullSubcategory} : Simple X ↔ Simple X.obj := by
  have hι := P.preservesMonomorphisms_ι_of_isNormalEpiCategory
  refine ⟨fun h => ⟨fun {Y} f _ => ?_⟩, fun h => ⟨fun {Y} f _ => ?_⟩⟩
  · let Y' : P.FullSubcategory := ⟨Y, P.prop_of_mono f X.property⟩
    let f' : Y' ⟶ X := homMk f
    have : Mono f' := P.ι.mono_of_mono_map (inferInstanceAs (Mono f))
    have key := Simple.mono_isIso_iff_nonzero f'
    refine ⟨fun hi hf => ?_, fun hf => ?_⟩
    · have : IsIso f' :=
        have : IsIso (P.ι.map f') := hi
        isIso_of_fully_faithful P.ι f'
      exact key.1 this (hom_ext _ hf)
    · have : IsIso f' := key.2 fun e => hf (congrArg (fun g => g.hom) e)
      exact P.ι.map_isIso f'
  · have : Mono f.hom := inferInstanceAs (Mono (P.ι.map f))
    have key := Simple.mono_isIso_iff_nonzero f.hom
    refine ⟨fun hi hf => ?_, fun hf => ?_⟩
    · exact key.1 (P.ι.map_isIso f) (congrArg (fun g => g.hom) hf)
    · have : IsIso (P.ι.map f) := key.2 fun e => hf (hom_ext _ e)
      exact isIso_of_fully_faithful P.ι f

/-- A subobject-closed full subcategory of a semisimple category is semisimple. -/
theorem isSemisimpleCategory_fullSubcategory [HasSchurDecomposition C] :
    HasSchurDecomposition P.FullSubcategory where
  decompose X := by
    obtain ⟨n, f, b, hf, ⟨hb⟩, ⟨e⟩⟩ := HasSimpleBiproducts.decompose X.obj
    have hpt : P b.pt := P.prop_of_iso e X.property
    have hmem : ∀ i, P (f i) := fun i => P.prop_of_mono (b.retract i).i hpt
    let b' : Bicone fun i => (⟨f i, hmem i⟩ : P.FullSubcategory) :=
      { pt := ⟨b.pt, hpt⟩
        π := fun i => homMk (b.π i)
        ι := fun i => homMk (b.ι i)
        ι_π := fun i j => by
          ext
          rcases eq_or_ne i j with rfl | h
          · simp
          · simp [h, bicone_ι_π_ne b h] }
    refine ⟨n, _, b', fun i => (simple_fullSubcategory_iff P).2 (hf i),
      ⟨isBilimitOfTotal b' ?_⟩, ⟨P.isoMk e⟩⟩
    refine P.ι.map_injective ?_
    simp only [Functor.map_sum]
    exact IsBilimit.total hb
  isIso_of_ne_zero := by
    intro X Y sx sy f hf
    have := (simple_fullSubcategory_iff P).mp sx
    have := (simple_fullSubcategory_iff P).mp sy
    have e : IsIso f.hom := isIso_of_hom_simple (show f.hom ≠ 0 from fun h => hf (hom_ext _ h))
    have : IsIso (P.ι.map f) := e
    exact isIso_of_fully_faithful P.ι f

/-- A subobject-closed full subcategory has no more classes of simple objects than the ambient
category. -/
theorem finite_simpleClass_fullSubcategory [Finite (SimpleClass C)] :
    Finite (SimpleClass P.FullSubcategory) := by
  let x (i : SimpleClass P.FullSubcategory) : SimpleClass C :=
    haveI := (simple_fullSubcategory_iff P).mp (SimpleClass.simple_rep i)
    SimpleClass.of i.rep.obj
  refine Finite.of_injective x fun i j h => ?_
  have := (simple_fullSubcategory_iff P).mp (SimpleClass.simple_rep i)
  have := (simple_fullSubcategory_iff P).mp (SimpleClass.simple_rep j)
  obtain ⟨e⟩ := SimpleClass.of_eq_iff.mp (show SimpleClass.of i.rep.obj = SimpleClass.of j.rep.obj from h)
  exact SimpleClass.eq_of_iso (P.isoMk e)

/-- The hom spaces of a full subcategory are finite dimensional when the ambient ones are. -/
theorem finite_hom_fullSubcategory (k : Type*) [Semiring k] [Linear k C]
    (X Y : P.FullSubcategory) [Module.Finite k (X.obj ⟶ Y.obj)] : Module.Finite k (X ⟶ Y) :=
  Module.Finite.equiv (InducedCategory.homLinearEquiv (R := k)
    (F := FullSubcategory.obj) (X := X) (Y := Y)).symm

end CatLib.FusionCategory
