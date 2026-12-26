/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:11:43 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.TensorAdjunction
public import CatLib.FusionCategory.Finiteness.ModularTables
public import CatLib.FusionCategory.Finiteness.WeaklyIntegral
public import CatLib.FusionCategory.Grothendieck.TableDimension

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
universe u w v

/-- Each multiplication matrix has row sums at most `n B`. Thus the sum
of the squared spectral radii of all `n` matrices is at most `n (n B)²`. -/
theorem FusionTable.globalFPDim_le_of_coeff_bound {n B : ℕ} (t : FusionTable n)
    (h : ∀ i j l, t i j l ≤ B) : t.globalFPDim ≤ (↑(n * (n * B) ^ 2) : ℝ) := by
  have rows (i j : Fin n) : ∑ l, t i j l * 1 ≤ n * B * 1 := by
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun l _ => h i j l))
  simpa using t.globalFPDim_le_of_rowBounds (fun _ => 1) (fun _ => n * B)
    (fun _ => Nat.zero_lt_one) rows

/-- Uniform rank and multiplicity bounds give `FPdim(C) ≤ r (r B)²`. -/
theorem fusionGlobalFPDim_le_of_rank_and_multiplicity (k : Type*) [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [FusionCategory k C] {r B : ℕ}
    (hr : Nat.card (SimpleClass C) ≤ r)
    (hb : ∀ i j l : SimpleClass C, fusionMultiplicity k i.rep j.rep l.rep ≤ B) :
    fusionGlobalFPDim (C := C) k ≤ (↑(r * (r * B) ^ 2) : ℝ) := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  let e := (Fintype.equivFin (SimpleClass C)).symm
  rw [Nat.card_eq_fintype_card] at hr
  rw [← categoryTable_globalFPDim k e]
  apply ((categoryTable k e).globalFPDim_le_of_coeff_bound
    (fun i j l => hb (e i) (e j) (e l))).trans
  exact_mod_cast Nat.mul_le_mul hr (Nat.pow_le_pow_left (Nat.mul_le_mul_right B hr) 2)

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] {I : Type w}
    (C : I → Type u) [∀ i, Category.{v} (C i)] [∀ i, FusionCategory k (C i)]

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

/-- A family of bounded rank with bounded simple fusion multiplicities has
a finite list of representatives up to linear monoidal equivalence. -/
theorem finite_tensor_family_of_bounded_rank_and_multiplicity {r B : ℕ}
    (hr : ∀ i, Nat.card (SimpleClass (C i)) ≤ r)
    (hb : ∀ i, ∀ a b c : SimpleClass (C i), fusionMultiplicity k a.rep b.rep c.rep ≤ B) :
    ∃ T : Finset I, ∀ i, ∃ j ∈ T, ∃ E : C j ≌ C i,
      E.functor.Linear k ∧ Nonempty E.functor.Monoidal :=
  finite_tensor_family_of_bounded_dimension k C fun i =>
    fusionGlobalFPDim_le_of_rank_and_multiplicity k (hr i) (hb i)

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

/-- In a ribbon family, finiteness up to linear ribbon equivalence is
equivalent to simultaneous bounds on rank and simple fusion multiplicities. -/
theorem finite_ribbon_quotient_iff_bounded_rank_and_multiplicity :
    Finite (Quotient (RibbonStructure.familySetoid k r)) ↔
      ∃ n B : ℕ, (∀ i, Nat.card (SimpleClass (C i)) ≤ n) ∧
        ∀ i, ∀ a b c : SimpleClass (C i), fusionMultiplicity k a.rep b.rep c.rep ≤ B := by
  rw [finite_ribbon_quotient_iff_bounded_dimension]
  constructor
  · rintro ⟨D,h⟩
    let fin (i : I) := FiniteAbelianCategory.finite_simples (C := C i) (k := k)
    let ft (i : I) := Fintype.ofFinite (SimpleClass (C i))
    refine ⟨⌈D⌉₊, ⌈D⌉₊, fun i => ?_, fun i a b c => ?_⟩
    · rw [Nat.card_eq_fintype_card]
      exact_mod_cast (rank_le_globalFPDim (C := C i) k).trans ((h i).trans (Nat.le_ceil D))
    · exact_mod_cast (fusionMultiplicity_le_globalFPDim k a b c).trans
        ((h i).trans (Nat.le_ceil D))
  · rintro ⟨n, B, hn, hb⟩
    exact ⟨_, fun i => fusionGlobalFPDim_le_of_rank_and_multiplicity k (hn i) (hb i)⟩

end CatLib
