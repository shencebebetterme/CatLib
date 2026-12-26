/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 20:01:45 +08:00
-/
module

public import CatLib.Models.SlTwo.ADE.Matrices
import CatLib.Models.SlTwo.ADE.MatrixCandidates
import CatLib.Models.SlTwo.ADE.Classification
import CatLib.Models.SlTwo.ADE.Invariance
import CatLib.Models.SlTwo.ADE.InvarianceExceptional

/-! # ADE classification of the physical invariants of SU(2)

The shifted labels classify positive levels. Here we work with the
categorical normalization, include level zero and remove the coincidence
at level two before counting the distinct matrices.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo
open Matrix
set_option backward.isDefEq.respectTransparency false

open Height in
/-- The three exceptional invariants and explicit separation from A and D.
The shifted-weight classification and separation arguments are adapted from
quantum-topology 4934c65, © 2026 Anthropic PBC, Apache-2.0 (R813–816). -/
theorem exceptional_invariants :
    (SlTwo.IsInvariant 10 exceptionalE6 ∧ exceptionalE6 ≠ 1 ∧
        exceptionalE6 ≠ dSeriesMatrix 10) ∧
      (SlTwo.IsInvariant 16 exceptionalE7 ∧ exceptionalE7 ≠ 1 ∧
        exceptionalE7 ≠ dSeriesMatrix 16) ∧
      SlTwo.IsInvariant 28 exceptionalE8 ∧ exceptionalE8 ≠ 1 ∧
        exceptionalE8 ≠ dSeriesMatrix 28 := by
  rw [← toMatrix_candD (k := 10) (by decide), ← toMatrix_candD (k := 16) (by decide),
    ← toMatrix_candD (k := 28) (by decide), ← toMatrix_candA, ← toMatrix_candA, ← toMatrix_candA,
    ← toMatrix_candE6, ← toMatrix_candE7, ← toMatrix_candE8]
  have key : ∀ {k : ℕ} {z w : ℕ → ℕ → ℤ} (a b : Fin (k + 1)),
      z (a + 1) (b + 1) ≠ w (a + 1) (b + 1) →
      toMatrix k z ≠ toMatrix k w := by
    intro k z w a b h e
    have e' := congrFun (congrFun e a) b
    simp only [toMatrix, Matrix.of_apply] at e'
    exact h (by exact_mod_cast e')
  exact ⟨⟨invariant_toMatrix isInvariant_candE6,
      key ⟨0, by norm_num⟩ ⟨6, by norm_num⟩ (by decide),
      key ⟨0, by norm_num⟩ ⟨6, by norm_num⟩ (by decide)⟩,
    ⟨invariant_toMatrix isInvariant_candE7,
      key ⟨2, by norm_num⟩ ⟨8, by norm_num⟩ (by decide),
      key ⟨2, by norm_num⟩ ⟨8, by norm_num⟩ (by decide)⟩,
    invariant_toMatrix isInvariant_candE8,
      key ⟨0, by norm_num⟩ ⟨10, by norm_num⟩ (by decide),
      key ⟨0, by norm_num⟩ ⟨10, by norm_num⟩ (by decide)⟩

/-- Level two is the coincidence D₃ = A₃. -/
theorem dSeries_two : dSeriesMatrix 2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [dSeriesMatrix,Matrix.one_apply,Nat.even_iff]

/-- At all higher even levels the spin-1/2 label distinguishes D from A. -/
theorem dSeries_ne_one (k : ℕ) (hk : 4 ≤ k) : dSeriesMatrix k ≠ 1 := by
  let i : Weight k := ⟨1,by omega⟩
  intro h
  have e := congrFun (congrFun h i) i
  have p : (1 : ℕ) + 1 ≠ k := by omega
  simp [dSeriesMatrix,i,p] at e

/-- The distinct possibilities, including the trivial level. The D series
starts at level four so that no matrix is listed twice. -/
inductive ADE : (k : ℕ) → Matrix (Weight k) (Weight k) ℂ → Prop
  | A (k : ℕ) : ADE k 1
  | D (k : ℕ) (hk : 4 ≤ k) (even : Even k) : ADE k (dSeriesMatrix k)
  | E6 : ADE 10 exceptionalE6
  | E7 : ADE 16 exceptionalE7
  | E8 : ADE 28 exceptionalE8

open Height in
theorem ADE.invariant {k : ℕ} {Z : Matrix (Weight k) (Weight k) ℂ} (h : ADE k Z) :
    SlTwo.IsInvariant k Z := by
  cases h with
  | A k => exact IsModularInvariant.one _ _ _
  | D k hk even =>
    rw [← toMatrix_candD even]
    exact invariant_toMatrix (isInvariant_candD (by rw [Nat.even_iff] at even; omega) (by omega))
  | E6 => exact exceptional_invariants.1.1
  | E7 => exact exceptional_invariants.2.1.1
  | E8 => exact exceptional_invariants.2.2.1

open Height in
/-- Cappelli–Itzykson–Zuber classification, including levels zero and two. -/
theorem invariant_iff_ade (k : ℕ) (Z : Matrix (Weight k) (Weight k) ℂ) :
    SlTwo.IsInvariant k Z ↔ ADE k Z := by
  refine ⟨fun h => ?_, ADE.invariant⟩
  by_cases hk : 1 ≤ k
  · obtain ⟨z, hz, rfl⟩ := of_invariant h
    obtain ⟨C, hC, hzC⟩ := hz.classification (by omega)
    have e : toMatrix k z = toMatrix k C := by
      ext a b
      simp [toMatrix, hzC (a + 1) (b + 1) (by omega) (by omega) (by omega) (by omega)]
    rw [e]
    rcases hC with rfl | ⟨h2, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩
    · rw [toMatrix_candA]
      exact .A _
    · have he : Even k := Nat.even_iff.2 (by omega)
      rw [toMatrix_candD he]
      by_cases hd : 4 ≤ k
      · exact .D k hd he
      obtain rfl : k = 2 := by rw [Nat.even_iff] at he; omega
      rw [dSeries_two]
      exact .A _
    · obtain rfl : k = 10 := by omega
      rw [toMatrix_candE6]
      exact .E6
    · obtain rfl : k = 16 := by omega
      rw [toMatrix_candE7]
      exact .E7
    · obtain rfl : k = 28 := by omega
      rw [toMatrix_candE8]
      exact .E8
  obtain rfl : k = 0 := by omega
  have e : Z = 1 := by
    ext i j
    have z : ∀ a : Weight 0, a = 0 := fun a => Subsingleton.elim (α := Fin 1) a 0
    rw [z i,z j,h.vacuum,Matrix.one_apply_eq]
  rw [e]
  exact .A _

/-- Number of distinct physical invariants. The three exceptional levels
each have A, D and one exceptional matrix. -/
def invariantCount (k : ℕ) : ℕ :=
  if k = 10 ∨ k = 16 ∨ k = 28 then 3 else if 4 ≤ k ∧ Even k then 2 else 1

theorem invariants_nonexceptional (k : ℕ) (hn : ¬ (k = 10 ∨ k = 16 ∨ k = 28)) :
    {Z | IsInvariant k Z} =
      if 4 ≤ k ∧ Even k then {dSeriesMatrix k, 1} else {1} := by
  ext Z
  rw [Set.mem_ofPred_eq,invariant_iff_ade]
  constructor
  · intro h
    cases h with
    | A k => split <;> simp
    | D k hk he => rw [ite_eq_left ⟨hk,he⟩]; simp
    | E6 => exact (hn (.inl rfl)).elim
    | E7 => exact (hn (.inr (.inl rfl))).elim
    | E8 => exact (hn (.inr (.inr rfl))).elim
  · split
    · rename_i p
      rintro (rfl|h)
      · exact .D _ p.1 p.2
      · rw [Set.mem_singleton_iff] at h
        rw [h]
        exact .A _
    · intro h
      rw [Set.mem_singleton_iff] at h
      rw [h]
      exact .A _

private theorem ncard_exceptional (k : ℕ) (hk : 4 ≤ k) (E : Matrix (Weight k) (Weight k) ℂ)
    (h : E ≠ 1 ∧ E ≠ dSeriesMatrix k)
    (he : Even k) (e : ADE k E)
    (only : ∀ Z, ADE k Z → Z = E ∨ Z = dSeriesMatrix k ∨ Z = 1) :
    {Z | IsInvariant k Z}.ncard = 3 := by
  have s : {Z | IsInvariant k Z} = {E,dSeriesMatrix k,1} := by
    ext Z
    rw [Set.mem_ofPred_eq,invariant_iff_ade]
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    refine ⟨only Z,?_⟩
    rintro (rfl|rfl|rfl)
    · exact e
    · exact .D _ hk he
    · exact .A _
  rw [s,Set.ncard_insert_of_notMem (by simp [h.1,h.2]),Set.ncard_pair (dSeries_ne_one k hk)]

theorem invariant_ncard (k : ℕ) : {Z | IsInvariant k Z}.ncard = invariantCount k := by
  unfold invariantCount
  split
  · rename_i p
    obtain ⟨a,b,c⟩ := exceptional_invariants
    rcases p with rfl|rfl|rfl
    · exact ncard_exceptional 10 (by decide) _ a.2 (by decide) .E6
        fun _ h => by cases h <;> simp
    · exact ncard_exceptional 16 (by decide) _ b.2 (by decide) .E7
        fun _ h => by cases h <;> simp
    · exact ncard_exceptional 28 (by decide) _ c.2 (by decide) .E8
        fun _ h => by cases h <;> simp
  · rename_i p
    rw [invariants_nonexceptional k p]
    split
    · rename_i h
      exact Set.ncard_pair (dSeries_ne_one k h.1)
    · exact Set.ncard_singleton _

end CatLib.SlTwo
