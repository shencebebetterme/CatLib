module

public import CatLib.FusionCategory.Dimension.TensorAdjunction
public import CatLib.FusionCategory.Finiteness.ModularTables
public import CatLib.FusionCategory.Finiteness.WeaklyIntegral

/-! # Finiteness under a bound on Frobenius–Perron dimension

The rank and every fusion coefficient are at most `FPdim(C)`. This gives
a finite list of tensor representatives even when the ranks vary.
Every ribbon family refining this list has finite quotient.

See Bruillard, Ng, Rowell and Wang, *Rank-finiteness for modular categories*,
Corollary 3.13 and Lemma 3.14.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
universe u w

variable (k : Type) [Field k] [IsAlgClosed k] [CharZero k] {I : Type w}
    (C : I → Type u) [∀ i, Category.{0} (C i)] [∀ i, FusionCategory k (C i)]

/-- A single bound `FPdim(Cᵢ) ≤ D` gives finitely many tensor equivalence
classes without specifying the rank. The representatives belong to the family. -/
theorem finite_tensor_family_of_bounded_dimension {D : ℝ}
    (h : ∀ i, fusionGlobalFPDim (C := C i) k ≤ D) :
    ∃ T : Finset I, ∀ i, ∃ j ∈ T, ∃ E : C j ≌ C i,
      E.functor.Linear k ∧ Nonempty E.functor.Monoidal := by
  let fin (i : I) := FiniteAbelianCategory.finite_simples (C := C i) (k := k)
  let ft (i : I) := Fintype.ofFinite (SimpleClass (C i))
  let rank (i : I) := Fintype.card (SimpleClass (C i))
  have hr : (Set.range rank).Finite := by
    apply (Set.finite_Iic ⌈D⌉₊).subset
    rintro _ ⟨i,rfl⟩
    exact_mod_cast (rank_le_globalFPDim (C := C i) k).trans ((h i).trans (Nat.le_ceil D))
  refine finite_representatives_of_finite_range rank hr
    (fun j i => ∃ E : C j ≌ C i, E.functor.Linear k ∧ Nonempty E.functor.Monoidal) ?_
  intro n _
  let J := {i // rank i = n}
  let e (j : J) : Fin n ≃ SimpleClass (C j) :=
    (finCongr j.property.symm).trans (Fintype.equivFin _).symm
  apply finite_tensor_family_of_finite_tables k (C := fun j : J => C j) e
  apply (boundedFusionTables_finite n ⌈D⌉₊).subset
  rintro _ ⟨j,rfl⟩
  exact categoryTable_mem_bounded k (e j) ((h j).trans (Nat.le_ceil D))

variable {C} [∀ i, BraidedCategory (C i)] (r : ∀ i, RibbonStructure (C i))

/-- Bounded Frobenius–Perron dimension is equivalent to finiteness of
linear ribbon equivalence classes for an arbitrary family. -/
theorem finite_ribbon_quotient_iff_bounded_dimension :
    Finite (Quotient (RibbonStructure.familySetoid k r)) ↔
      ∃ D : ℝ, ∀ i, fusionGlobalFPDim (C := C i) k ≤ D := by
  constructor
  · intro h
    let dim (q : Quotient (RibbonStructure.familySetoid k r)) :=
      fusionGlobalFPDim (C := C q.out) k
    obtain ⟨D,hd⟩ := (Set.finite_range dim).bddAbove
    refine ⟨D,fun i => ?_⟩
    let q := Quotient.mk (RibbonStructure.familySetoid k r) i
    have e : RibbonStructure.EquivalentOver k (r q.out) (r i) := Quotient.exact (Quotient.out_eq q)
    obtain ⟨F,_⟩ := e
    rw [← fusionGlobalFPDim_equivalence k F.equiv]
    exact hd (Set.mem_range_self q)
  · rintro ⟨D,h⟩
    obtain ⟨T,ht⟩ := finite_tensor_family_of_bounded_dimension k C h
    obtain ⟨S,hs⟩ := RibbonStructure.finite_family_of_tensor_representatives k r T ht
    exact RibbonStructure.finite_quotient_of_representatives k r S hs

end CatLib
