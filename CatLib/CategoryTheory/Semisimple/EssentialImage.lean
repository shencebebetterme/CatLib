/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 13:45:06 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.SimpleEmbedding
import CatLib.CategoryTheory.Semisimple.SimpleSubobjects
public import CatLib.CategoryTheory.Linear.Semisimple
public import CatLib.CategoryTheory.RetractImage

/-! # Semisimple objects in the essential image

A fully faithful additive functor between abelian categories reflects finite
semisimplicity. Each summand of the image is a retract and hence lifts, and
faithfulness suffices to reflect simplicity. No exactness is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

/-- A faithful functor between abelian categories preserving zero morphisms
reflects simplicity, even if it need not preserve monomorphisms. -/
theorem simple_of_faithful_obj (F : C ⥤ D) [F.Faithful] [F.PreservesZeroMorphisms]
    (X : C) [Simple (F.obj X)] : Simple X where
  mono_isIso_iff_nonzero {Y} f _ := by
    rw [ne_eq, ← F.map_eq_zero_iff]
    constructor
    · intro h
      exact (Simple.mono_isIso_iff_nonzero (F.map f)).mp inferInstance
    · intro h
      have := F.epi_of_epi_map (epi_of_nonzero_to_simple h)
      exact isIso_of_mono_of_epi f

/-- A finite direct sum decomposition into simple objects lifts through a
fully faithful additive functor by splitting the corresponding idempotents. -/
theorem IsFiniteSemisimple.of_fullyFaithful (F : C ⥤ D) [F.Additive] [F.Full] [F.Faithful]
    {X : C} (d : IsFiniteSemisimple (F.obj X)) : IsFiniteSemisimple X := by
  obtain ⟨n, V, s, ⟨e⟩⟩ := d
  have lifts (i : Fin n) : F.essImage (V i) :=
    mem_essImage_of_retract (.ofFullyFaithful F) (X := X)
      ⟨biproduct.ι V i ≫ e.inv, e.hom ≫ biproduct.π V i, by simp⟩
  let U (i : Fin n) := (lifts i).witness
  let u (i : Fin n) : F.obj (U i) ≅ V i := (lifts i).getIso
  refine ⟨n, U, fun i => ?_, ⟨F.preimageIso
    (e ≪≫ (biproduct.mapIso u).symm ≪≫ (F.mapBiproduct U).symm)⟩⟩
  have := (Simple.iff_of_iso (u i)).mpr (s i)
  exact simple_of_faithful_obj F (U i)

/-- A finite semisimple object lifts through an additive functor once
each of its simple constituents lifts. The source need only have finite
direct sums. -/
theorem IsFiniteSemisimple.mem_essImage_of_simple_lifts {A : Type*} [Category* A]
    [Preadditive A] [HasFiniteBiproducts A] (F : A ⥤ D) [F.Additive] {Y : D}
    (ss : IsFiniteSemisimple Y)
    (lifts : ∀ Z : D, Simple Z → (∃ f : Z ⟶ Y, f ≠ 0) → F.essImage Z) :
    F.essImage Y := by
  classical
  obtain ⟨n,V,s,⟨e⟩⟩ := ss
  have m (i : Fin n) : F.essImage (V i) := by
    let := s i
    refine lifts _ (s i) ⟨biproduct.ι V i ≫ e.inv, fun z => ?_⟩
    exact id_nonzero _ (by simpa using congrArg (· ≫ e.hom ≫ biproduct.π V i) z)
  let U (i : Fin n) := (m i).witness
  exact ⟨⨁ U,⟨F.mapBiproduct U ≪≫ biproduct.mapIso (fun i => (m i).getIso) ≪≫ e.symm⟩⟩

/-- Every simple constituent of a finite semisimple object in the image
of a fully faithful functor lifts if the source splits idempotents. -/
theorem IsFiniteSemisimple.simple_mem_essImage {A : Type*} [Category* A]
    [IsIdempotentComplete A] {F : A ⥤ D} (ff : F.FullyFaithful) {Y Z : D} [Simple Z]
    (ss : IsFiniteSemisimple Y) (hy : F.essImage Y) {f : Z ⟶ Y} (hf : f ≠ 0) :
    F.essImage Z := by
  obtain ⟨t,ht⟩ := ss.simple_map_retract hf
  obtain ⟨X,⟨e⟩⟩ := hy
  exact mem_essImage_of_retract ff (X := X) ⟨f ≫ e.inv,e.hom ≫ t,by simp [ht]⟩

/-- The essential image on a finite semisimple object is determined by
its simple constituents. Neither exactness nor a linear structure is required. -/
theorem IsFiniteSemisimple.mem_essImage_iff_simple_lifts {A : Type*} [Category* A]
    [Preadditive A] [HasFiniteBiproducts A] [IsIdempotentComplete A]
    {F : A ⥤ D} [F.Additive] (ff : F.FullyFaithful) {Y : D} (ss : IsFiniteSemisimple Y) :
    F.essImage Y ↔ ∀ Z : D, Simple Z → (∃ f : Z ⟶ Y, f ≠ 0) → F.essImage Z := by
  refine ⟨?_,ss.mem_essImage_of_simple_lifts F⟩
  rintro h Z s ⟨f,hf⟩
  exact ss.simple_mem_essImage ff h hf

/-- In a semisimple abelian target, an additive functor from a category
with finite sums is essentially surjective once its image contains all
simple objects. The empty sum accounts for the zero object. -/
theorem essSurj_of_simple_lifts {A D : Type*} [Category* A] [Category* D]
    [Preadditive A] [HasFiniteBiproducts A] [Abelian D] (F : A ⥤ D) [F.Additive]
    (ss : ∀ Y : D, IsFiniteSemisimple Y) (lifts : ∀ Y : D, Simple Y → F.essImage Y) :
    F.EssSurj :=
  ⟨fun Y => (ss Y).mem_essImage_of_simple_lifts F (fun Z s _ => lifts Z s)⟩

end CatLib
