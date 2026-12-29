/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 13:45:06 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.SimpleEmbedding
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

/-- In a semisimple abelian target, an additive functor from a category
with finite sums is essentially surjective once its image contains all
simple objects. The empty sum accounts for the zero object. -/
theorem essSurj_of_simple_lifts {A D : Type*} [Category* A] [Category* D]
    [Preadditive A] [HasFiniteBiproducts A] [Abelian D] (F : A ⥤ D) [F.Additive]
    (ss : ∀ Y : D, IsFiniteSemisimple Y) (lifts : ∀ Y : D, Simple Y → F.essImage Y) :
    F.EssSurj := by
  constructor
  intro Y
  obtain ⟨n,V,s,⟨e⟩⟩ := ss Y
  let U (i : Fin n) := (lifts (V i) (s i)).witness
  exact ⟨⨁ U,⟨F.mapBiproduct U ≪≫ biproduct.mapIso (fun i => (lifts (V i) (s i)).getIso)
    ≪≫ e.symm⟩⟩

end CatLib
