/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:36:38 +08:00
-/
module

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:21:02 +08:00
-/

public import CatLib.CategoryTheory.Monoidal.LaxTensorLift
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-! # Restricting a functor to a full subcategory of its target

The essential image of the restriction is detected by the inclusion.
For a fully faithful functor this gives an equivalence onto the full
subcategory exactly when every object there lies in the essential image.
The object property need not be closed under isomorphisms.
-/

@[expose] public section
namespace CategoryTheory.ObjectProperty

variable {C D : Type*} [Category* C] [Category* D]
    (P : ObjectProperty D) (F : C ⥤ D) (m : ∀ X, P (F.obj X))

/-- Corestriction uses the same inverse on morphisms as the original functor. -/
def fullyFaithfulLift (ff : F.FullyFaithful) : (P.lift F m).FullyFaithful :=
  Functor.FullyFaithful.ofCompFaithful (G := P.ι) ff

theorem lift_essImage_iff (Y : P.FullSubcategory) :
    (P.lift F m).essImage Y ↔ F.essImage Y.obj := by
  constructor
  · rintro ⟨X,⟨e⟩⟩
    exact ⟨X,⟨P.ι.mapIso e⟩⟩
  · rintro ⟨X,⟨e⟩⟩
    exact ⟨X,⟨P.isoMk e⟩⟩

theorem lift_essSurj_iff : (P.lift F m).EssSurj ↔ P ≤ F.essImage :=
  ⟨fun e Y hY => (P.lift_essImage_iff F m ⟨Y,hY⟩).mp (e.mem_essImage _),
    fun h => ⟨fun Y => (P.lift_essImage_iff F m Y).mpr (h Y.obj Y.property)⟩⟩

/-- For a fully faithful functor, essential surjectivity is the only
remaining condition for the lifted functor to be an equivalence. -/
theorem lift_isEquivalence_iff (ff : F.FullyFaithful) :
    (P.lift F m).IsEquivalence ↔ P ≤ F.essImage := by
  let := ff.full
  let := ff.faithful
  rw [← P.lift_essSurj_iff F m]
  exact ⟨fun _ => inferInstance,fun _ => {}⟩

/-- An equivalence with the prescribed full subcategory. Its composite
with the inclusion is definitionally the original functor. -/
noncomputable def liftEquivalence (ff : F.FullyFaithful) (cover : P ≤ F.essImage) :
    C ≌ P.FullSubcategory :=
  letI := (P.lift_isEquivalence_iff F m ff).mpr cover
  (P.lift F m).asEquivalence

theorem lift_linear (k : Type*) [CommSemiring k] [Preadditive C] [Preadditive D]
    [Linear k C] [Linear k D] [F.Linear k] : (P.lift F m).Linear k :=
  ⟨fun f c => P.hom_ext (F.map_smul c f)⟩

/-- The corestriction of a braided functor to a full monoidal subcategory
has the same tensor and braiding comparisons. -/
@[instance_reducible] def braidedLift [MonoidalCategory C] [MonoidalCategory D]
    [BraidedCategory C] [BraidedCategory D] [P.IsMonoidal] [F.Braided] :
    letI := CatLib.monoidalLift P F m
    (P.lift F m).Braided :=
  letI := CatLib.monoidalLift P F m
  { braided := fun X Y => P.hom_ext (Functor.LaxBraided.braided (F := F) X Y) }

end CategoryTheory.ObjectProperty
