/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:48:13 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.ModularBound
public import CatLib.FusionCategory.Finiteness.ModularRank

/-! # Modular families of bounded rank

The normalized dimension row of a modular category of rank `n` belongs
to `rankSolutions n`. Its Perron entry is `1 / FPdim(C)`. Taking the
reciprocal norms of all entries for all ranks `n ≤ N` gives a common
set of possible dimensions without choosing numberings for a family.

The only arithmetic input for the finiteness assertions is finiteness of
the indicated solution sets. See Bruillard, Ng, Rowell and Wang,
*Rank-finiteness for modular categories*, §3.2, Theorem 3.11.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
universe u v w

/-- Candidate values `1 / ‖uᵢ‖` for the global Frobenius–Perron dimension
over all positive proper unit rows of lengths at most `N`. -/
def modularFPDimCandidates (N : ℕ) : Set ℝ :=
  ⋃ n ∈ Set.Iic N, ⋃ a ∈ rankSolutions n, Set.range fun i : Fin n => ‖((a i).val.val : ℂ)‖⁻¹

/-- The largest candidate when the set is finite and nonempty. -/
def modularFPDimBound (N : ℕ) : ℝ := sSup (modularFPDimCandidates N)

variable {N : ℕ}

theorem modularFPDimCandidates_finite (h : ∀ n ≤ N, (rankSolutions n).Finite) :
    (modularFPDimCandidates N).Finite :=
  (Set.finite_Iic N).biUnion fun n hn => (h n hn).biUnion fun _ _ => Set.finite_range _

section Single
variable {C : Type u} [Category.{v} C] [FusionCategory ℂ C] [BraidedCategory C]
    (r : RibbonStructure C) (hm : r.IsModular ℂ) (hr : Nat.card (SimpleClass C) ≤ N)

include hm hr

/-- The Perron row identifies `FPdim(C)` among the dimension candidates.
This inclusion is independent of finiteness of the solution sets. -/
theorem modular_globalFPDim_mem_candidates :
    fusionGlobalFPDim (C := C) ℂ ∈ modularFPDimCandidates N := by
  let := FiniteAbelianCategory.finite_simples (k := ℂ) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  rw [Nat.card_eq_fintype_card] at hr
  let e := (Fintype.equivFin (SimpleClass C)).symm
  obtain ⟨a, ha, eq⟩ := modular_rank_solution r hm e
  obtain ⟨j, hj⟩ := exists_modularWeight_inv_eq_globalFPDim r hm
  obtain ⟨i, rfl⟩ := e.surjective j
  refine Set.mem_biUnion (Set.mem_Iic.mpr hr) (Set.mem_biUnion ha ⟨i, ?_⟩)
  change ‖((a i).val.val : ℂ)‖⁻¹ = _
  rw [eq, Complex.norm_real, Real.norm_of_nonneg (modularWeight_pos r _).le, hj]

/-- A single bound depending only on `N` works even for non-pseudo-unitary
categories and for all choices of object and morphism universes. -/
theorem modular_globalFPDim_le_of_bounded_rows (h : ∀ n ≤ N, (rankSolutions n).Finite) :
    fusionGlobalFPDim (C := C) ℂ ≤ modularFPDimBound N :=
  le_csSup (modularFPDimCandidates_finite h).bddAbove
    (modular_globalFPDim_mem_candidates r hm hr)

end Single

/-- Finitely many distinct global Frobenius–Perron dimensions occur in a
bounded-rank family, provided the corresponding unit rows are finite. -/
theorem finite_modular_dimensions_of_bounded_rows
    {I : Type w} {C : I → Type u} [∀ i, Category.{v} (C i)]
    [∀ i, FusionCategory ℂ (C i)] [∀ i, BraidedCategory (C i)]
    (r : ∀ i, RibbonStructure (C i)) (hm : ∀ i, (r i).IsModular ℂ)
    (hr : ∀ i, Nat.card (SimpleClass (C i)) ≤ N) (h : ∀ n ≤ N, (rankSolutions n).Finite) :
    (Set.range fun i => fusionGlobalFPDim (C := C i) ℂ).Finite := by
  apply (modularFPDimCandidates_finite h).subset
  rintro _ ⟨i, rfl⟩
  exact modular_globalFPDim_mem_candidates (r i) (hm i) (hr i)

section Family
variable {I : Type w} {C : I → Type u} [∀ i, Category.{0} (C i)]
    [∀ i, FusionCategory ℂ (C i)] [∀ i, BraidedCategory (C i)]
    (r : ∀ i, RibbonStructure (C i)) (hm : ∀ i, (r i).IsModular ℂ)
    (hr : ∀ i, Nat.card (SimpleClass (C i)) ≤ N)

include hm hr

/-- Finiteness of the unit rows through rank `N` implies finiteness up
to linear ribbon equivalence for every modular family of rank at most `N`. -/
theorem finite_modular_quotient_of_bounded_rows (h : ∀ n ≤ N, (rankSolutions n).Finite) :
    Finite (Quotient (RibbonStructure.familySetoid ℂ r)) :=
  (finite_ribbon_quotient_iff_bounded_dimension ℂ r).mpr
    ⟨modularFPDimBound N, fun i => modular_globalFPDim_le_of_bounded_rows (r i) (hm i) (hr i) h⟩

/-- Representatives for varying ranks can be chosen from the original
family. No numbering or uniform choice of simple objects is required. -/
theorem finite_modular_family_of_bounded_rows (h : ∀ n ≤ N, (rankSolutions n).Finite) :
    ∃ T : Finset I, ∀ i, ∃ j ∈ T, RibbonStructure.EquivalentOver ℂ (r j) (r i) :=
  (finite_quotient_iff_finite_representatives (RibbonStructure.familySetoid ℂ r)).mp
    (finite_modular_quotient_of_bounded_rows r hm hr h)

end Family
end CatLib
