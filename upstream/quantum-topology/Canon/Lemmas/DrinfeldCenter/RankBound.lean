/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The rank of the Drinfeld centre of a pre-modular category.
-/
public import Canon.Lemmas.Semisimple.HandlePower
public import Canon.Lemmas.TensorCat.CentralizerModular
public import Canon.Lemmas.TensorCat.RankBound
public import Canon.Lemmas.TensorCat.SimpleClassSubcategory
public import Canon.Lemmas.TensorCat.VecG.SuperModels
public import Mathlib.Algebra.CharP.CharAndCard
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.SimpleRing.Basic

@[expose] public section
/-! # The rank of the Drinfeld centre of a pre-modular category -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w v v₁ v₂ u u₁ u₂

namespace TensorCat

section FullyFaithful

variable (k : Type w) [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [IsLocallyFinite k C]
  [IsSemisimple C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [IsLocallyFinite k D]
  [IsSemisimple D]
  (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Full] [F.Faithful]

omit [IsSemisimple D] in
include k in
/-- A fully faithful linear functor from a locally finite semisimple category over an
algebraically closed field to a locally finite category reflects simple objects. -/
theorem simple_of_simple_map_of_full (X : C) (h : Simple (F.obj X)) : Simple X := by
  refine simple_of_finrank_end_eq_one k _ ?_
  rw [← finrank_hom_map k F X X]
  exact (bijective_algebraMap_end_iff_finrank _).mp (IsLocallyFinite.bijective_algebraMap_end k _)

/-- The chosen representative of a class of simple objects of the target of a fully faithful
linear functor lies in the essential image of the functor exactly when the class is the image
of a class of simple objects of the source. -/
theorem SimpleClass.essImage_out_iff (a : SimpleClass D) :
    F.essImage a.out ↔ ∃ c : SimpleClass C, SimpleClass.mapOfFull k F c = a := by
  constructor
  · rintro ⟨X, ⟨e⟩⟩
    have hFX : Simple (F.obj X) := Simple.of_iso e
    have hX : Simple X := simple_of_simple_map_of_full k F X hFX
    obtain ⟨i⟩ := SimpleClass.nonempty_out_mk_iso X
    obtain ⟨j⟩ := SimpleClass.nonempty_out_mapOfFull_iso k F (SimpleClass.mk X)
    exact ⟨SimpleClass.mk X, SimpleClass.eq_of_nonempty_out_iso ⟨j ≪≫ F.mapIso i ≪≫ e⟩⟩
  · rintro ⟨c, rfl⟩
    obtain ⟨j⟩ := SimpleClass.nonempty_out_mapOfFull_iso k F c
    exact ⟨c.out, ⟨j.symm⟩⟩

end FullyFaithful

end TensorCat
