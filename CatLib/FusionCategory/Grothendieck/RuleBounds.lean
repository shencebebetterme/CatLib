/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:58:10 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.CategoryRelabeling
public import CatLib.FusionCategory.Grothendieck.TableDimension
public import CatLib.FusionRing.Table.CoefficientBound

/-! # Sharp bounds from a fusion rule

A relabeling transfers the maximum multiplicity as well as the global
Frobenius–Perron dimension. The multiplicity statement applies to any
nonempty finite table, without requiring fusion axioms.
-/

@[expose] public section
namespace CatLib.FusionTable
open CategoryTheory Finset

variable {n : ℕ} {t : FusionTable n} {I : Type*} {N : I → I → I → ℕ}

/-- There is an actual triple of labels attaining the maximum. -/
theorem exists_eq_multiplicity [NeZero n] (t : FusionTable n) :
    ∃ i j k, t i j k = t.multiplicity := by
  obtain ⟨i,_,hi⟩ := univ.exists_mem_eq_sup univ_nonempty fun i =>
    univ.sup fun j => univ.sup (t i j)
  obtain ⟨j,_,hj⟩ := univ.exists_mem_eq_sup univ_nonempty fun j => univ.sup (t i j)
  obtain ⟨k,_,hk⟩ := univ.exists_mem_eq_sup univ_nonempty (t i j)
  exact ⟨i,j,k,(hi.trans (hj.trans hk)).symm⟩

namespace Relabels

theorem coefficient_le (r : Relabels N t) (i j k : I) : N i j k ≤ t.multiplicity := by
  obtain ⟨e,he⟩ := r
  exact (he i j k).trans_le (t.coefficient_le_multiplicity _ _ _)

theorem attains_bound [NeZero n] (r : Relabels N t) {m : ℕ} (bound : t.multiplicity ≤ m) :
    (∃ i j k, N i j k = m) ↔ t.multiplicity = m := by
  constructor
  · rintro ⟨i,j,k,h⟩
    exact le_antisymm bound (h.symm.trans_le (r.coefficient_le i j k))
  · intro h
    obtain ⟨i,j,k,eq⟩ := t.exists_eq_multiplicity
    obtain ⟨e,he⟩ := r.symm
    exact ⟨e i,e j,e k,(he i j k).symm.trans (eq.trans h)⟩

theorem global_dimension {K : Type*} [Field K] [IsAlgClosed K]
    {C : Type*} [Category* C] [FusionCategory K C] (r : Relabels (categoryRule K C) t) :
    fusionGlobalFPDim (C := C) K = t.globalFPDim := by
  obtain ⟨e,he⟩ := r.exists_categoryTable
  rw [← categoryTable_globalFPDim K e,he]

end Relabels
end CatLib.FusionTable
