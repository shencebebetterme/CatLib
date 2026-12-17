/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:15:31 +08:00
-/
module

public import Mathlib.Data.Set.Finite.Lattice

/-! # Finite representatives in a family

Finite covers for a relation `R` can be assembled fiberwise, or obtained
by choosing one element of each nonempty part of a finite cover. For
an equivalence relation, a finite cover is equivalent to a finite quotient.
-/

@[expose] public section

namespace CatLib

/-- A family has a finite cover under `R` if its index map has finite
range and each fiber has such a cover with representatives in the fiber. -/
theorem finite_representatives_of_finite_range {I A : Type*} (f : I → A)
    (hf : (Set.range f).Finite) (R : I → I → Prop)
    (fiber : ∀ a ∈ Set.range f, ∃ T : Finset {i // f i = a},
      ∀ i : {i // f i = a}, ∃ j ∈ T, R j i) :
    ∃ T : Finset I, ∀ i, ∃ j ∈ T, R j i := by
  classical
  have := hf.to_subtype
  let S (a : Set.range f) := (fiber a.val a.property).choose
  let U (a : Set.range f) := Subtype.val '' (S a : Set {i // f i = a.val})
  have hu : (⋃ a, U a).Finite :=
    Set.finite_iUnion fun a => (S a).finite_toSet.image Subtype.val
  refine ⟨hu.toFinset,fun i => ?_⟩
  let a : Set.range f := ⟨f i,Set.mem_range_self i⟩
  obtain ⟨j,hj,h⟩ := (fiber a.val a.property).choose_spec ⟨i,rfl⟩
  exact ⟨j.val,hu.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨a,j,hj,rfl⟩),h⟩

/-- Suppose finitely many labels cover `I` and any two indices carrying the
same label are related by `R`. Choose one representative of each used label.
The labels may overlap and may include unused elements. -/
theorem finite_representatives_of_finite_cover {I A : Type*} [Finite A]
    (P : A → I → Prop) (R : I → I → Prop)
    (cover : ∀ i, ∃ a, P a i) (compatible : ∀ a j i, P a j → P a i → R j i) :
    ∃ T : Finset I, ∀ i, ∃ j ∈ T, R j i := by
  classical
  let pick : {a : A // ∃ i, P a i} → I := fun a => a.property.choose
  have hf := Set.finite_range pick
  refine ⟨hf.toFinset,fun i => ?_⟩
  obtain ⟨a,ha⟩ := cover i
  let x : {a : A // ∃ i, P a i} := ⟨a,i,ha⟩
  exact ⟨pick x,hf.mem_toFinset.mpr ⟨x,rfl⟩,compatible a _ i x.property.choose_spec ha⟩

/-- A finite family meeting every equivalence class gives a finite quotient. -/
theorem finite_quotient_of_representatives {I : Type*} (s : Setoid I) (T : Finset I)
    (h : ∀ i, ∃ j ∈ T, s.r j i) : Finite (Quotient s) := by
  apply Finite.of_surjective (fun i : T => Quotient.mk s i.val)
  intro q
  obtain ⟨i,rfl⟩ := Quotient.exists_rep q
  obtain ⟨j,hj,e⟩ := h i
  exact ⟨⟨j,hj⟩,Quotient.sound e⟩

/-- Finiteness of `I / s` is equivalent to a finite choice of representatives
from `I`, including when the family is empty. -/
theorem finite_quotient_iff_finite_representatives {I : Type*} (s : Setoid I) :
    Finite (Quotient s) ↔ ∃ T : Finset I, ∀ i, ∃ j ∈ T, s.r j i := by
  classical
  refine ⟨fun h => ?_,fun ⟨T,h⟩ => finite_quotient_of_representatives s T h⟩
  have hf := Set.finite_range (Quotient.out : Quotient s → I)
  refine ⟨hf.toFinset,fun i => ?_⟩
  let q : Quotient s := Quotient.mk s i
  exact ⟨q.out,hf.mem_toFinset.mpr ⟨q,rfl⟩,Quotient.exact (Quotient.out_eq q)⟩

end CatLib
