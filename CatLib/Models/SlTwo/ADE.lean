/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 20:01:45 +08:00
-/
module

public import CatLib.Modular.Invariant
public import CatLib.Models.SlTwo.Crossing
public import Canon.AffineSl2.ModularInvariant
import Canon.AffineSl2.ModularInvariant.Proofs.Invariance
import Canon.AffineSl2.ModularInvariant.Proofs.Classification

/-! # ADE classification for the modular data of SU(2)

The categorical Hopf matrix has vacuum entry one. Kac–Peterson uses a
unitary matrix and a common phase in the translation generator. We compare
both generators before transferring the classification (R813–816).
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo
open Matrix
open scoped Real
set_option backward.isDefEq.respectTransparency false

/-- Invariants in the normalization used by the ribbon category. -/
abbrev IsInvariant (k : ℕ) (Z : Matrix (Weight k) (Weight k) ℂ) :=
  IsModularInvariant 0 (complexS k) (twist k) Z

/-- The common scalar in the translation matrix, from central charge
`3 k / (k + 2)`. -/
def vacuumPhase (k : ℕ) : ℂ := Complex.exp (-π * Complex.I * k / (4 * ((k : ℂ) + 2)))

theorem affine_sMatrix (k : ℕ) :
    AffineSl2.sMatrix k = (sineMatrix k 0 0 : ℂ) • complexS k := by
  ext a b
  change (↑(Real.sqrt (2 / ((k : ℝ) + 2)) *
    Real.sin (π * (((a.val : ℝ) + 1) * ((b.val : ℝ) + 1)) / ((k : ℝ) + 2))) : ℂ) =
      (sineMatrix k 0 0 : ℂ) * (sMatrix k a b : ℂ)
  rw [← Complex.ofReal_mul,sMatrix_def,mul_div_cancel₀ _ (sineMatrix_zero_zero_ne_zero k),
    sineMatrix_def,mul_assoc π]

theorem affine_tMatrix (k : ℕ) :
    AffineSl2.tMatrix k = diagonal fun a => vacuumPhase k * twist k a := by
  unfold AffineSl2.tMatrix
  congr 1
  funext a
  rw [vacuumPhase,twist_def,← Complex.exp_add]
  congr 1
  have n : (k : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : k + 2 ≠ 0)
  field_simp
  ring

/-- Equivalent tests for a physical invariant. -/
theorem affine_invariant_iff (k : ℕ) (Z : Matrix (Weight k) (Weight k) ℂ) :
    AffineSl2.IsModularInvariant k Z ↔ IsInvariant k Z := by
  have n : (sineMatrix k 0 0 : ℂ) ≠ 0 := by exact_mod_cast sineMatrix_zero_zero_ne_zero k
  rw [IsInvariant,← IsModularInvariant.scale_iff (b := vacuumPhase k) n (Complex.exp_ne_zero _),
    ← affine_sMatrix]
  constructor
  · intro h
    refine ⟨h.exists_natCast,h.vacuum,h.mul_sMatrix.symm,IsModularInvariant.diagonal_iff.mp ?_⟩
    rw [← affine_tMatrix]
    exact h.mul_tMatrix.symm
  · intro h
    exact ⟨h.multiplicity,h.vacuum,h.commute.eq.symm,by rw [affine_tMatrix]; exact h.diagonal.eq.symm⟩

/-- Level two is the coincidence D₃ = A₃. -/
theorem dSeries_two : AffineSl2.dSeriesMatrix 2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [AffineSl2.dSeriesMatrix,Matrix.one_apply,Nat.even_iff]

/-- At all higher even levels the spin-1/2 label distinguishes D from A. -/
theorem dSeries_ne_one (k : ℕ) (hk : 4 ≤ k) : AffineSl2.dSeriesMatrix k ≠ 1 := by
  let i : Weight k := ⟨1,by omega⟩
  intro h
  have e := congrFun (congrFun h i) i
  have p : (1 : ℕ) + 1 ≠ k := by omega
  simp [AffineSl2.dSeriesMatrix,i,p] at e

/-- The distinct possibilities, including the trivial level. The D series
starts at level four so that no matrix is listed twice. -/
inductive ADE : (k : ℕ) → Matrix (Weight k) (Weight k) ℂ → Prop
  | A (k : ℕ) : ADE k 1
  | D (k : ℕ) (hk : 4 ≤ k) (even : Even k) : ADE k (AffineSl2.dSeriesMatrix k)
  | E6 : ADE 10 AffineSl2.exceptionalE6
  | E7 : ADE 16 AffineSl2.exceptionalE7
  | E8 : ADE 28 AffineSl2.exceptionalE8

theorem ADE.invariant {k : ℕ} {Z : Matrix (Weight k) (Weight k) ℂ} (h : ADE k Z) :
    IsInvariant k Z := by
  cases h with
  | A k =>
    by_cases hk : 1 ≤ k
    · exact (affine_invariant_iff _ _).mp (AffineSl2.isModularInvariant_one_proved k hk)
    exact IsModularInvariant.one _ _ _
  | D k hk even =>
    exact (affine_invariant_iff _ _).mp
      (AffineSl2.isModularInvariant_dSeriesMatrix_proved k (by omega) even)
  | E6 => exact (affine_invariant_iff _ _).mp AffineSl2.isModularInvariant_exceptional_proved.1.1
  | E7 => exact (affine_invariant_iff _ _).mp AffineSl2.isModularInvariant_exceptional_proved.2.1.1
  | E8 => exact (affine_invariant_iff _ _).mp AffineSl2.isModularInvariant_exceptional_proved.2.2.1

/-- Cappelli–Itzykson–Zuber classification, at every natural level. -/
theorem invariant_iff_ade (k : ℕ) (Z : Matrix (Weight k) (Weight k) ℂ) :
    IsInvariant k Z ↔ ADE k Z := by
  refine ⟨fun h => ?_,ADE.invariant⟩
  by_cases hk : 1 ≤ k
  · have ht := (affine_invariant_iff k Z).mpr h
    rcases AffineSl2.isModularInvariant_classification_proved k hk Z ht with
      rfl | ⟨he,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .A _
    · by_cases hd : 4 ≤ k
      · exact .D k hd he
      obtain rfl : k = 2 := by rw [Nat.even_iff] at he; omega
      rw [dSeries_two]
      exact .A _
    · exact .E6
    · exact .E7
    · exact .E8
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

open AffineSl2 in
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

open AffineSl2 in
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

open AffineSl2 in
theorem invariant_ncard (k : ℕ) : {Z | IsInvariant k Z}.ncard = invariantCount k := by
  unfold invariantCount
  split
  · rename_i p
    obtain ⟨a,b,c⟩ := isModularInvariant_exceptional_proved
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
