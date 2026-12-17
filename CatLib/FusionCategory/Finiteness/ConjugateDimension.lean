/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:18:01 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.WeaklyIntegral
public import CatLib.FusionCategory.Finiteness.ModularBound
public import CatLib.FusionCategory.Pointed.Rank
public import CatLib.FusionCategory.Sphericalization.IntrinsicDNumber
public import CatLib.FusionCategory.Dimension.GaloisConjugate

/-! # Fixed global dimension for categories with a pseudo-unitary conjugate

The Frobenius–Perron dimensions lie among the roots of a single
polynomial, so one bound controls the ranks and all multiplication tables.
The conjugating automorphism may vary with the category.

See Ostrik, *Remarks on global dimensions of fusion categories*,
Theorem 5.1.1, in the case of a pseudo-unitary conjugate.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Polynomial
open scoped Classical

/-- Fix `dim(Cᵢ) = D` for a family of complex fusion categories. If
each admits a pseudo-unitary Galois conjugate, one integer `B` bounds
the rank and puts every numbering into the finite set
`boundedFusionTables n B` for its rank `n ≤ B`. -/
theorem bounded_tables_of_conjugate_dimension {I : Type*} (C : I → Type*)
    [∀ i, Category* (C i)] [∀ i, FusionCategory ℂ (C i)] [∀ i, Fintype (SimpleClass (C i))] {D : ℂ}
    (dim : ∀ i, ∃ e : ∀ j : SimpleClass (C i), j.rep ≅ (doubleDual (C i)).obj j.rep,
      categoricalDimOfIso ℂ e = D)
    (positive : ∀ i, ∃ σ : ℂ ≃ₐ[ℚ] ℂ,
      letI := FusionCategory.conjugate (C := C i) σ.toRingEquiv
      IsPseudoUnitary (C i)) :
    ∃ B : ℕ, ∀ i, ∀ {n : ℕ} (e : Fin n ≃ SimpleClass (C i)),
      n ≤ B ∧ categoryTable ℂ e ∈ boundedFusionTables n B := by
  let p := minpoly ℤ D
  obtain ⟨B,hB⟩ := (((p.aroots ℂ).toFinset.image Complex.re).finite_toSet).bddAbove
  refine ⟨⌈B⌉₊,?_⟩
  intro i n number
  obtain ⟨e,he⟩ := dim i
  obtain ⟨σ,hs⟩ := positive i
  have val := (pseudoUnitary_conjugate_iff_dimension σ e).mp hs
  rw [he] at val
  have alg : IsIntegral ℤ D := he ▸ IntrinsicSphericalization.intrinsicDimension_isIntegral e
  have root : σ D ∈ p.aroots ℂ := by
    refine mem_aroots.mpr ⟨minpoly.ne_zero alg,?_⟩
    change aeval ((σ.toAlgHom.restrictScalars ℤ) D) (minpoly ℤ D) = 0
    rw [aeval_algHom_apply, minpoly.aeval, map_zero]
  have fp : fusionGlobalFPDim (C := C i) ℂ ≤ B :=
    hB (Finset.mem_image.mpr ⟨σ D, Multiset.mem_toFinset.mpr root, by rw [val,Complex.ofReal_re]⟩)
  have bound := fp.trans (Nat.le_ceil B)
  refine ⟨?_,categoryTable_mem_bounded ℂ number bound⟩
  have card : n = Fintype.card (SimpleClass (C i)) := by simpa using Fintype.card_congr number
  rw [card]
  exact_mod_cast (rank_le_globalFPDim (C := C i) ℂ).trans bound

/-- For complex fusion categories with small Hom spaces, fixed intrinsic
dimension and a pseudo-unitary conjugate for each member, finitely many
linear tensor equivalence classes exhaust the family. -/
theorem finite_tensor_family_of_conjugate_dimension {I : Type*} (C : I → Type*)
    [∀ i, Category.{0} (C i)] [∀ i, FusionCategory ℂ (C i)] {D : ℂ}
    (dim : ∀ i, ∃ e : ∀ j : SimpleClass (C i), j.rep ≅ (doubleDual (C i)).obj j.rep,
      categoricalDimOfIso ℂ e = D)
    (positive : ∀ i, ∃ σ : ℂ ≃ₐ[ℚ] ℂ,
      letI := FusionCategory.conjugate (C := C i) σ.toRingEquiv
      IsPseudoUnitary (C i)) :
    ∃ T : Finset I, ∀ i, ∃ j ∈ T, ∃ E : C j ≌ C i,
      E.functor.Linear ℂ ∧ Nonempty E.functor.Monoidal := by
  let ft (i : I) := SimpleClass.fintype ℂ (C i)
  obtain ⟨B,h⟩ := bounded_tables_of_conjugate_dimension C dim positive
  let e (i : I) := (Fintype.equivFin (SimpleClass (C i))).symm
  apply finite_tensor_family_of_bounded_rank_and_multiplicity ℂ C (r := B) (B := B)
  · intro i
    rw [Nat.card_eq_fintype_card]
    exact (h i (e i)).1
  · intro i a b c
    obtain ⟨T,ht⟩ := (h i (e i)).2
    obtain ⟨x,rfl⟩ := (e i).surjective a
    obtain ⟨y,rfl⟩ := (e i).surjective b
    obtain ⟨z,rfl⟩ := (e i).surjective c
    change categoryTable ℂ (e i) x y z ≤ B
    rw [← ht]
    exact Nat.le_of_lt_succ (T x y z).isLt

end CatLib
