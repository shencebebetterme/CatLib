/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import CatLib.FusionCategory.Center.DualMultiplicity
public import CatLib.FusionCategory.Indicators.FrobeniusSchur

/-! # The rank-fifteen obstruction for the vector (0, 3)

Proposition 10.1 of *The Morita class of the Fibonacci Hecke category of type A3*
uses pivot rows 9, 4, 15. Their nonunit entries are denoted by `r, s, t`.
We count the columns directly, without enumerating Gram factorizations.
-/

@[expose] public section
namespace CatLib.MoritaClassification
open Finset

/-- For the residual Gram matrix with rows `(3,3,1), (3,6,5), (1,5,19)`,
the number of nonunit columns is at most twelve or exactly eighteen.
It suffices that each zero-indicator column has a distinct partner with
the same last coordinate. -/
theorem pivot_card_dichotomy {ι : Type*} (I : Finset ι) (r s t : ι → ℕ)
    (rr : ∑ i ∈ I, r i * r i = 3) (rs : ∑ i ∈ I, r i * s i = 3)
    (rt : ∑ i ∈ I, r i * t i = 1) (ss : ∑ i ∈ I, s i * s i = 6)
    (st : ∑ i ∈ I, s i * t i = 5) (tt : ∑ i ∈ I, t i * t i = 19)
    (nonzero : ∀ i ∈ I, 0 < r i + s i + t i)
    (row : ∀ i ∈ I, s i ≤ 2 * r i + 2 * t i)
    (indicator : ∀ i ∈ I, s i ≤ 1)
    (paired : ∀ i ∈ I, s i = 0 → ∃ j ∈ I, j ≠ i ∧ s j = 0 ∧ t j = t i) :
    I.card ≤ 12 ∨ I.card = 18 := by
  classical
  -- Equality in the first Gram entry forces every positive r to have r = s = 1.
  have le (i : ι) (hi : i ∈ I) : r i * s i ≤ r i * r i := by
    by_cases h : r i = 0
    · simp [h]
    exact Nat.mul_le_mul_left _ ((indicator i hi).trans (Nat.pos_of_ne_zero h))
  have support (i : ι) (hi : i ∈ I) : r i = 0 ∨ r i = 1 ∧ s i = 1 := by
    have eq := (sum_eq_sum_iff_of_le le).mp (rs.trans rr.symm) i hi
    by_cases h : r i = 0
    · exact .inl h
    have := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h) eq
    have := indicator i hi
    omega
  -- Among the (0,1) columns, the sum of t - 1 is exactly one.
  let slack (i : ι) := s i * t i + r i * r i - (r i * t i + s i * s i)
  have slack_sum : ∑ i ∈ I, slack i = 1 := by
    have eq : ∑ i ∈ I, (slack i + (r i * t i + s i * s i)) =
        ∑ i ∈ I, (s i * t i + r i * r i) := by
      apply sum_congr rfl
      intro i hi
      apply Nat.sub_add_cancel
      rcases support i hi with hr | ⟨hr, hs⟩
      · have := row i hi
        have := indicator i hi
        rcases show s i = 0 ∨ s i = 1 by omega with hs | hs <;>
          simp [hr, hs]; omega
      · simp [hr, hs]
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, rt, ss, st, rr] at eq
    omega
  -- The remaining columns have t ≥ 1. Charge each of them its excess over one square.
  let excess (i : ι) := if s i = 0 then t i * t i - 1 else 0
  have count : I.card + ∑ i ∈ I, excess i = 18 := by
    have eq : ∑ i ∈ I, (t i * t i + 2 * (r i * t i) + 3 * (s i * s i)) =
        ∑ i ∈ I, (3 * (s i * t i) + 1 + 2 * (r i * r i) + excess i) := by
      apply sum_congr rfl
      intro i hi
      rcases support i hi with hr | ⟨hr, hs⟩
      · have := indicator i hi
        rcases show s i = 0 ∨ s i = 1 by omega with hs | hs
        · have pos : 1 ≤ t i := by have := nonzero i hi; omega
          have bound := Nat.mul_le_mul pos pos
          simp [excess, hr, hs]
          omega
        · have bound := (single_le_sum (f := slack) (fun _ _ => Nat.zero_le _) hi).trans_eq slack_sum
          simp [slack, hr, hs] at bound
          have := row i hi
          rcases show t i = 1 ∨ t i = 2 by omega with ht | ht <;>
            simp [excess, hr, hs, ht]
      · have bound := (single_le_sum (f := fun j => r j * t j)
            (fun _ _ => Nat.zero_le _) hi).trans_eq rt
        simp [hr] at bound
        rcases show t i = 0 ∨ t i = 1 by omega with ht | ht <;>
          simp [excess, hr, hs, ht]
    simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, mul_one,
      tt, rt, ss, st, rr] at eq
    omega
  -- A positive excess costs at least three for each member of a pair.
  by_cases zero : ∀ i ∈ I, excess i = 0
  · rw [sum_eq_zero zero] at count
    exact .inr (by omega)
  push Not at zero
  obtain ⟨i, hi, h⟩ := zero
  have hs : s i = 0 := by by_contra hn; simp [excess, hn] at h
  have ht : 2 ≤ t i := by
    by_contra hn
    rcases show t i = 0 ∨ t i = 1 by omega with ht | ht <;> simp [excess, ht] at h
  have bound : 3 ≤ excess i := by
    have := Nat.mul_le_mul ht ht
    simp [excess, hs]
    omega
  obtain ⟨j, hj, ne, sj, tj⟩ := paired i hi hs
  have eq : excess j = excess i := by simp [excess, sj, hs, tj]
  have pair := sum_le_sum_of_subset (f := excess)
    (show ({j, i} : Finset ι) ⊆ I from insert_subset hj (singleton_subset_iff.mpr hi))
  rw [sum_insert (by simpa using ne), sum_singleton, eq] at pair
  exact .inl (by omega)

noncomputable section
open CategoryTheory MonoidalCategory

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

/-- The contribution of the nonunit simples to `dim Hom(A,B)`. -/
def nonunitHomRank (A B : C) : ℕ :=
  Module.finrank ℂ (A ⟶ B) -
    Module.finrank ℂ (𝟙_ C ⟶ A) * Module.finrank ℂ (𝟙_ C ⟶ B)

variable [Fintype (SimpleClass C)]
open scoped Classical

/-- Removing the tensor-unit column from the multiplicity matrix subtracts
the outer product of its multiplicity vector. -/
theorem nonunitHomRank_eq (A B : C) :
    nonunitHomRank A B = ∑ i ∈ univ.erase (fusionUnitClass (C := C) ℂ),
      Module.finrank ℂ (i.rep ⟶ A) * Module.finrank ℂ (i.rep ⟶ B) := by
  let m (i : SimpleClass C) (X : C) := Module.finrank ℂ (i.rep ⟶ X)
  have gram : Module.finrank ℂ (A ⟶ B) = ∑ i, m i A * m i B := by
    refine (hom_finrank_map_eq_sum_simples ℂ (𝟭 C) A B).trans (sum_congr rfl ?_)
    intro i _
    change m i B * Module.finrank ℂ (A ⟶ i.rep) = _
    rw [← simple_hom_finrank_swap ℂ i.rep A, mul_comm]
  have unit (X : C) : m (fusionUnitClass ℂ) X = Module.finrank ℂ (𝟙_ C ⟶ X) :=
    (Linear.homCongr ℂ (fusionUnitClassRepIso ℂ) (Iso.refl X)).finrank_eq
  rw [nonunitHomRank, gram, ← sum_erase_add _ _ (mem_univ (fusionUnitClass ℂ)),
    unit, unit, Nat.add_sub_cancel]

/-- Proposition 10.1, case `(a,c) = (0,3)`. In a pivotal complex fusion category,
let `R,S,T` denote the restrictions of the three pivot objects. Assume the
residual Hom dimensions in the paper, the second-indicator formula for
nonunits, and self-duality of `T`. The support condition follows from
nonzero pivot columns and the row inequality `s ≤ 2r + 2t`.
These data exclude rank fifteen. -/
theorem rankFifteen_excluded_of_pivots (p : PivotalStructure C) (R S T : C)
    (dualT : T ≅ Tᘁ)
    (rr : nonunitHomRank R R = 3) (rs : nonunitHomRank R S = 3)
    (rt : nonunitHomRank R T = 1) (ss : nonunitHomRank S S = 6)
    (st : nonunitHomRank S T = 5) (tt : nonunitHomRank T T = 19)
    (support : ∀ i : SimpleClass C, i ≠ fusionUnitClass ℂ →
      0 < Module.finrank ℂ (i.rep ⟶ R) + Module.finrank ℂ (i.rep ⟶ T))
    (ind : ∀ i : SimpleClass C, i ≠ fusionUnitClass ℂ →
      secondIndicator p i.rep = (Module.finrank ℂ (i.rep ⟶ S) : ℂ)) :
    Fintype.card (SimpleClass C) ≠ 15 := by
  intro rank
  let I := univ.erase (fusionUnitClass (C := C) ℂ)
  let m (X : C) (i : SimpleClass C) := Module.finrank ℂ (i.rep ⟶ X)
  have pos (i) (hi : i ∈ I) : 0 < m R i + m T i := support i (mem_erase.mp hi).1
  have indicator (i) (hi : i ∈ I) : secondIndicator p i.rep = (m S i : ℂ) :=
    ind i (mem_erase.mp hi).1
  have bound (i) (hi : i ∈ I) : m S i ≤ 1 := by
    have sign := secondIndicator_simple p i.rep
    rw [indicator i hi] at sign
    rcases sign with h | h | h <;> have := congrArg Complex.re h <;> simp at this <;> norm_cast at this <;> omega
  rw [nonunitHomRank_eq] at rr rs rt ss st tt
  have count := pivot_card_dichotomy I (m R) (m S) (m T) rr rs rt ss st tt
    (fun i hi => by have := pos i hi; omega)
    (fun i hi => by have := pos i hi; have := bound i hi; omega) bound
  have paired (i) (hi : i ∈ I) (hs : m S i = 0) :
      ∃ j ∈ I, j ≠ i ∧ m S j = 0 ∧ m T j = m T i := by
    let j := fusionDualClass ℂ i
    let e : j.rep ≅ i.repᘁ := @SimpleClass.repOfIso _ _ _ (i.repᘁ) (simple_rightDual ℂ i.rep)
    have ne : j ≠ i := by
      intro h
      have sign := secondIndicator_selfDual p i.rep (eqToIso (congrArg SimpleClass.rep h.symm) ≪≫ e)
      simp [indicator i hi, hs] at sign
    have dz : secondIndicator p j.rep = 0 := by
      apply secondIndicator_of_not_selfDual
      rintro ⟨d⟩
      have eq : fusionDualClass ℂ j = j := by
        let := simple_rightDual ℂ j.rep
        exact (SimpleClass.of_eq_iff.mpr ⟨d.symm⟩).trans (SimpleClass.of_rep _)
      exact ne (eq.symm.trans (fusionDualClass_involutive ℂ i))
    have hj : j ∈ I := by
      apply mem_erase.mpr
      refine ⟨?_, mem_univ _⟩
      intro h
      rw [h, secondIndicator_iso p (fusionUnitClassRepIso ℂ), secondIndicator_unit] at dz
      exact one_ne_zero dz
    refine ⟨j, hj, ne, ?_, ?_⟩
    · simpa [indicator j hj] using dz
    · exact (Linear.homCongr ℂ e dualT).finrank_eq.trans
        (FusionCenter.rightDual_hom_finrank ℂ i.rep T)
  have card : I.card = 14 := by simp [I, card_erase_of_mem, rank]
  have := count paired
  omega

end

end CatLib.MoritaClassification
