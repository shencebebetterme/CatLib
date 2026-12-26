/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The classes of simple objects under a fully faithful functor, and a braided fusion category
inside its Drinfeld centre.
-/
public import Canon.Lemmas.DrinfeldCenter.Factorization
public import Canon.Lemmas.TensorCat.SplittingFamily

@[expose] public section
/-! # A braided fusion category inside its Drinfeld centre, on classes of simple objects -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple Module

universe w v v₁ v₂ u u₁ u₂

namespace TensorCat

section FullyFaithful

variable (k : Type w) [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [IsLocallyFinite k C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [IsLocallyFinite k D]
  [IsSemisimple D]
  (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Full] [F.Faithful]

include k in
/-- A fully faithful linear functor to a locally finite semisimple category over an
algebraically closed field sends simple objects to simple objects. -/
theorem simple_map_of_full (X : C) [Simple X] : Simple (F.obj X) := by
  refine simple_of_finrank_end_eq_one k _ ?_
  rw [finrank_hom_map k F X X]
  exact (bijective_algebraMap_end_iff_finrank X).mp (IsLocallyFinite.bijective_algebraMap_end k X)

/-- The map `[X] ↦ [F X]` induced on the classes of simple objects by a fully faithful linear
functor to a locally finite semisimple category over an algebraically closed field. -/
noncomputable def SimpleClass.mapOfFull (a : SimpleClass C) : SimpleClass D :=
  @SimpleClass.mk D _ _ (F.obj a.out) (simple_map_of_full k F a.out)

/-- The chosen representative of the image of a class is isomorphic to the image of the chosen
representative of the class. -/
theorem SimpleClass.nonempty_out_mapOfFull_iso (a : SimpleClass C) :
    Nonempty ((SimpleClass.mapOfFull k F a).out ≅ F.obj a.out) :=
  @SimpleClass.nonempty_out_mk_iso D _ _ (F.obj a.out) (simple_map_of_full k F a.out)

/-- The map induced on the classes of simple objects by a fully faithful functor is
injective. -/
theorem SimpleClass.mapOfFull_injective : Function.Injective (SimpleClass.mapOfFull k F) := by
  intro a b hab
  obtain ⟨ea⟩ := SimpleClass.nonempty_out_mapOfFull_iso k F a
  obtain ⟨eb⟩ := SimpleClass.nonempty_out_mapOfFull_iso k F b
  have e : F.obj a.out ≅ F.obj b.out :=
    ea.symm ≪≫ eqToIso (congrArg SimpleClass.out hab) ≪≫ eb
  exact SimpleClass.eq_of_nonempty_out_iso ⟨F.preimageIso e⟩

end FullyFaithful

end TensorCat
