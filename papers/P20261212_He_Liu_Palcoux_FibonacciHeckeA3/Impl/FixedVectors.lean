/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.GoldenRatio
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! # Normalized fixed vectors of the exceptional center

Proposition 2.1 of *The Morita class of the Fibonacci Hecke category of type A3*.
We use the twist exponents and the seven twist-one columns of `60 S` from
He, Liu and Palcoux,
[certificates/modular_datum.json](https://github.com/sebastienpalcoux/morita-fib-hecke-a3/blob/06791ddc0b73d60a93c07a86489a0de0fbd4b919/certificates/modular_datum.json).
The label order is zero-based. Each selected entry has zero imaginary term
in the file's encoding. A pair `(a,b)` below represents `a + bφ`.

The first three rows suffice for necessity. Sufficiency checks all 29 rows.
The rank functions implement the overlap identities used by the paper.
-/

@[expose] public section
namespace CatLib.MoritaClassification
open scoped goldenRatio

/-- Powers of a primitive sixtieth root in the diagonal twist matrix. -/
def twistExponent : Fin 29 → ℕ :=
  ![0, 0, 0, 0, 0, 15, 15, 45, 45, 0, 0, 12, 12, 48, 48, 24, 24, 36, 36, 20, 40, 8, 8, 32, 32, 28, 28, 52, 52]

/-- The seven labels with trivial twists in increasing order. -/
def twistOne : Fin 7 → Fin 29 := ![0, 1, 2, 3, 4, 9, 10]

/-- The seven columns of `60 S` on which a twist-fixed vector may be supported. -/
def scaledSKey (i : Fin 29) : Fin 7 → ℤ × ℤ :=
  match i.val with
  | 0 => ![(13, -8), (5, 8), (15, 0), (12, 0), (3, 0), (8, -4), (4, 4)]
  | 1 => ![(5, 8), (13, -8), (15, 0), (12, 0), (3, 0), (4, 4), (8, -4)]
  | 2 => ![(15, 0), (15, 0), (45, 0), (0, 0), (-15, 0), (0, 0), (0, 0)]
  | 3 => ![(12, 0), (12, 0), (0, 0), (36, 0), (24, 0), (-12, 0), (-12, 0)]
  | 4 => ![(3, 0), (3, 0), (-15, 0), (24, 0), (21, 0), (12, 0), (12, 0)]
  | 5 | 6 | 7 | 8 => ![(15, 0), (15, 0), (-15, 0), (0, 0), (-15, 0), (0, 0), (0, 0)]
  | 9 => ![(8, -4), (4, 4), (0, 0), (-12, 0), (12, 0), (28, -8), (20, 8)]
  | 10 => ![(4, 4), (8, -4), (0, 0), (-12, 0), (12, 0), (20, 8), (28, -8)]
  | 11 | 13 => ![(8, -4), (4, 4), (0, 0), (-12, 0), (12, 0), (-8, 4), (-4, -4)]
  | 12 | 14 => ![(4, 4), (8, -4), (0, 0), (-12, 0), (12, 0), (-4, -4), (-8, 4)]
  | 15 | 17 => ![(-12, 12), (0, -12), (0, 0), (12, 0), (-12, 0), (0, 12), (12, -12)]
  | 16 | 18 => ![(0, 12), (12, -12), (0, 0), (-12, 0), (12, 0), (-12, 12), (0, -12)]
  | _ => ![(-4, 8), (4, -8), (0, 0), (0, 0), (0, 0), (4, -8), (-4, 8)]

/-- Real value of the `(i, twistOne j)` entry of `60 S`. -/
noncomputable def scaledS (i : Fin 29) (j : Fin 7) : ℝ :=
  (scaledSKey i j).1 + (scaledSKey i j).2 * φ

/-- The normalized nonnegative integral solutions of `Sv = Tv = v`.
The twist equation is given as a support condition. -/
structure IsFixed (v : Fin 29 → ℕ) : Prop where
  unit : v 0 = 1
  support : ∀ i, twistExponent i ≠ 0 → v i = 0
  row : ∀ i, (∑ j, scaledS i j * v (twistOne j)) = 60 * (v i : ℝ)

private theorem row_restrict {v : Fin 29 → ℕ} (S : Fin 29 → Fin 29 → ℂ)
    (entries : ∀ i j, 60 * S i (twistOne j) = scaledS i j)
    (supp : ∀ i, twistExponent i ≠ 0 → v i = 0) (i : Fin 29) :
    ((∑ j, scaledS i j * v (twistOne j) : ℝ) : ℂ) = 60 * ∑ j, S i j * v j := by
  have inj : Function.Injective twistOne := by
    change ∀ ⦃i j : Fin 7⦄, twistOne i = twistOne j → i = j
    decide
  have eq : ∑ j, S i (twistOne j) * v (twistOne j) = ∑ j, S i j * v j := by
    refine (Finset.sum_image (f := fun j => S i j * v j) inj.injOn).symm.trans ?_
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have complete : ∀ l, twistExponent l = 0 → ∃ k, twistOne k = l := by decide
    have ne : twistExponent j ≠ 0 := fun h => by
      obtain ⟨k,hk⟩ := complete j h
      exact hj (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩)
    rw [supp j ne, Nat.cast_zero, mul_zero]
  push_cast
  simp_rw [← entries, mul_assoc]
  rw [← Finset.mul_sum, eq]

/-- In the full complex modular datum, only the seven indicated columns of
`S` affect the common fixed vectors. -/
theorem isFixed_of_ST {v : Fin 29 → ℕ} (unit : v 0 = 1) (S : Fin 29 → Fin 29 → ℂ)
    (entries : ∀ i j, 60 * S i (twistOne j) = scaledS i j)
    {ζ : ℂ} (prim : IsPrimitiveRoot ζ 60)
    (s : ∀ i, ∑ j, S i j * v j = (v i : ℂ))
    (t : ∀ i, ζ ^ twistExponent i * v i = (v i : ℂ)) : IsFixed v := by
  have supp (i) (hi : twistExponent i ≠ 0) : v i = 0 := by
    by_contra h
    have root := mul_right_cancel₀ (show (v i : ℂ) ≠ 0 by exact_mod_cast h)
      ((t i).trans (one_mul _).symm)
    have lt : ∀ j, twistExponent j < 60 := by decide
    exact hi (Nat.eq_zero_of_dvd_of_lt ((prim.pow_eq_one_iff_dvd _).mp root) (lt i))
  refine ⟨unit, supp, fun i => ?_⟩
  apply Complex.ofReal_injective
  rw [row_restrict S entries supp, s i]
  push_cast
  rfl

/-- Conversely, each solution of the reduced real equations is a fixed vector
of the full matrices with the indicated entries. -/
theorem IsFixed.fixed_ST {v : Fin 29 → ℕ} (h : IsFixed v) (S : Fin 29 → Fin 29 → ℂ)
    (entries : ∀ i j, 60 * S i (twistOne j) = scaledS i j) (ζ : ℂ) :
    (∀ i, ∑ j, S i j * v j = (v i : ℂ)) ∧ (∀ i, ζ ^ twistExponent i * v i = (v i : ℂ)) := by
  constructor
  · intro i
    apply mul_left_cancel₀ (show (60 : ℂ) ≠ 0 by norm_num)
    rw [← row_restrict S entries h.support, h.row]
    push_cast
    rfl
  · intro i
    by_cases hi : twistExponent i = 0
    · simp [hi]
    · simp [h.support i hi]

/-- The vector with parameters `a,c`, extended by zero away from the seven labels. -/
def candidate (a c : ℕ) (i : Fin 29) : ℕ :=
  if twistExponent i = 0 then
    match i.val with
    | 0 | 1 => 1
    | 2 => a
    | 3 => c
    | 4 => 2 - a
    | _ => 3 - a - c
  else 0

private def rowCoeffs (v : Fin 29 → ℕ) (i : Fin 29) : Prop :=
  (∑ j, (scaledSKey i j).1 * (v (twistOne j) : ℤ)) = 60 * (v i : ℤ) ∧
  (∑ j, (scaledSKey i j).2 * (v (twistOne j) : ℤ)) = 0

private theorem row_iff (v : Fin 29 → ℕ) (i : Fin 29) :
    (∑ j, scaledS i j * v (twistOne j)) = 60 * (v i : ℝ) ↔ rowCoeffs v i := by
  let A := ∑ j, (scaledSKey i j).1 * (v (twistOne j) : ℤ)
  let B := ∑ j, (scaledSKey i j).2 * (v (twistOne j) : ℤ)
  have expand : ∑ j, scaledS i j * v (twistOne j) = (A : ℝ) + B * φ := by
    dsimp only [A, B]
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    unfold scaledS
    ring
  rw [expand]
  constructor
  · intro h
    exact GoldenRatio.coeff (a := A) (b := B) (c := 60 * v i) (d := 0) (by simpa using h)
  · rintro ⟨ha,hb⟩
    change A = _ at ha
    change B = _ at hb
    simp [ha,hb]

/-- Proposition 2.1, necessity. The two coordinates `v 2` and `v 3` determine
the full vector, and nonnegativity confines them to a triangle. -/
theorem IsFixed.parameters {v : Fin 29 → ℕ} (h : IsFixed v) :
    v 2 ≤ 2 ∧ v 2 + v 3 ≤ 3 ∧ v = candidate (v 2) (v 3) := by
  have h₀ := (row_iff _ _).mp (h.row 0)
  have h₁ := (row_iff _ _).mp (h.row 1)
  have h₂ := (row_iff _ _).mp (h.row 2)
  simp [rowCoeffs, Fin.sum_univ_succ, scaledSKey, twistOne, h.unit] at h₀ h₁ h₂
  have v₁ : v 1 = 1 := by omega
  have v₄ : v 4 = 2 - v 2 := by omega
  have v₉ : v 9 = 3 - v 2 - v 3 := by omega
  have v₁₀ : v 10 = 3 - v 2 - v 3 := by omega
  refine ⟨by omega, by omega, ?_⟩
  funext i
  have labels : ∀ j, twistExponent j = 0 →
      j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 9 ∨ j = 10 := by decide
  by_cases hi : twistExponent i = 0
  · rcases labels i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h.unit
    · exact v₁
    · rfl
    · rfl
    · exact v₄
    · exact v₉
    · exact v₁₀
  · rw [h.support i hi, candidate, ite_eq_right hi]

set_option maxHeartbeats 3000000 in
private theorem all_rows : ∀ a : Fin 3, ∀ c : Fin 4, a.val + c.val ≤ 3 →
    ∀ i, rowCoeffs (candidate a c) i := by
  unfold rowCoeffs
  decide +kernel

/-- Sufficiency. The nine permitted vectors satisfy every modular equation. -/
theorem candidate_fixed {a c : ℕ} (ha : a ≤ 2) (hac : a + c ≤ 3) :
    IsFixed (candidate a c) := by
  have h := all_rows ⟨a, by omega⟩ ⟨c, by omega⟩ hac
  exact ⟨rfl, fun i hi => ite_eq_right hi, fun i => (row_iff _ _).mpr (h i)⟩

/-- Parameters in increasing order of Hecke module rank. -/
def parameters : Fin 9 → ℕ × ℕ :=
  ![(2,1), (1,2), (0,3), (2,0), (1,1), (0,2), (1,0), (0,1), (0,0)]

/-- The nine possible induced-unit vectors. -/
def fixedList (k : Fin 9) : Fin 29 → ℕ :=
  candidate (parameters k).1 (parameters k).2

/-- The exact list of solutions of the modular equations. This statement
does not assert that all nine arise from module categories. -/
theorem isFixed_iff {v : Fin 29 → ℕ} : IsFixed v ↔ ∃ k, v = fixedList k := by
  constructor
  · intro h
    obtain ⟨ha,hc,eq⟩ := h.parameters
    have all : ∀ a : Fin 3, ∀ c : Fin 4, a.val + c.val ≤ 3 →
        ∃ k, parameters k = (a.val,c.val) := by decide
    obtain ⟨k,hk⟩ := all ⟨v 2, by omega⟩ ⟨v 3, by omega⟩ hc
    exact ⟨k, by rw [fixedList, hk]; exact eq⟩
  · rintro ⟨k, rfl⟩
    have good : ∀ j, (parameters j).1 ≤ 2 ∧ (parameters j).1 + (parameters j).2 ≤ 3 :=
      by decide
    exact candidate_fixed (good k).1 (good k).2

/-- The scalar product of the two induced-unit vectors counts simple module
functors under the overlap formula. -/
def overlap (u v : Fin 29 → ℕ) : ℕ := ∑ i, u i * v i

/-- Overlap with the regular Hecke vector `(1,1,0,0,2,3,3)`. -/
def heckeRank (v : Fin 29 → ℕ) : ℕ := overlap (candidate 0 0) v

/-- Overlap with the exceptional vector `(1,1,2,1,0,0,0)`. -/
def exceptionalRank (v : Fin 29 → ℕ) : ℕ := overlap (candidate 2 1) v

/-- Squared norm of the transported unit. -/
def dualRank (v : Fin 29 → ℕ) : ℕ := overlap v v

/-- Theorem 6.1, numerical columns, with the ranks of the duals and
the overlaps with the exceptional induced unit. -/
theorem rank_table (k : Fin 9) :
    heckeRank (fixedList k) = ![2,4,6,8,10,12,16,18,24] k ∧
    dualRank (fixedList k) = ![7,8,15,8,7,12,12,15,24] k ∧
    exceptionalRank (fixedList k) = ![7,6,5,6,5,4,4,3,2] k := by
  revert k
  decide +kernel

private theorem rankIndex_injective : Function.Injective (fun i => heckeRank (fixedList i)) := by
  intro i j eq
  change heckeRank (fixedList i) = heckeRank (fixedList j) at eq
  rw [(rank_table i).1, (rank_table j).1] at eq
  exact (show ∀ i j : Fin 9, ![2,4,6,8,10,12,16,18,24] i =
    ![2,4,6,8,10,12,16,18,24] j → i = j by decide) i j eq

/-- The Hecke module rank determines the entire fixed vector. -/
theorem heckeRank_injective {u v : Fin 29 → ℕ} (hu : IsFixed u) (hv : IsFixed v)
    (eq : heckeRank u = heckeRank v) : u = v := by
  obtain ⟨i,rfl⟩ := isFixed_iff.mp hu
  obtain ⟨j,rfl⟩ := isFixed_iff.mp hv
  exact congrArg fixedList (rankIndex_injective eq)

/-- There are exactly nine normalized nonnegative integral fixed vectors. -/
theorem card_isFixed : Nat.card {v // IsFixed v} = 9 := by
  let f : Fin 9 → {v // IsFixed v} := fun k => ⟨fixedList k, isFixed_iff.mpr ⟨k,rfl⟩⟩
  have bij : Function.Bijective f := by
    constructor
    · intro i j eq
      have e := congrArg (fun v => heckeRank v.val) eq
      exact @rankIndex_injective i j e
    · intro v
      obtain ⟨i,hi⟩ := isFixed_iff.mp v.property
      exact ⟨i, Subtype.ext hi.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_fin]

namespace IsFixed
variable {v : Fin 29 → ℕ} (h : IsFixed v)
include h

/-- The Hecke and exceptional overlaps in terms of the two free entries. -/
theorem rank_formulas :
    heckeRank v = 2 + 2 * (2 - v 2) + 6 * (3 - v 2 - v 3) ∧
    exceptionalRank v = 2 + 2 * v 2 + v 3 ∧
    dualRank v = 2 + v 2 ^ 2 + v 3 ^ 2 + (2 - v 2) ^ 2 + 2 * (3 - v 2 - v 3) ^ 2 := by
  obtain ⟨i,rfl⟩ := isFixed_iff.mp h
  clear h
  revert i
  decide +kernel

/-- The regular Hecke vector is forced by the squared norm 24. -/
theorem dualRank_twentyFour_iff : dualRank v = 24 ↔ v = candidate 0 0 := by
  constructor
  · obtain ⟨i,rfl⟩ := isFixed_iff.mp h
    rw [(rank_table i).2.1]
    intro hi
    have only : ∀ j : Fin 9, ![7,8,15,8,7,12,12,15,24] j = 24 → j = 8 := by decide
    rw [only i hi]
    rfl
  · rintro rfl
    exact (rank_table 8).2.1

/-- There are precisely two candidates of dual rank seven. -/
theorem dualRank_seven_iff : dualRank v = 7 ↔ v = candidate 1 1 ∨ v = candidate 2 1 := by
  constructor
  · obtain ⟨i,rfl⟩ := isFixed_iff.mp h
    rw [(rank_table i).2.1]
    intro hi
    have only : ∀ j : Fin 9, ![7,8,15,8,7,12,12,15,24] j = 7 → j = 4 ∨ j = 0 :=
      by decide
    rcases only i hi with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  · rintro (rfl | rfl)
    · exact (rank_table 4).2.1
    · exact (rank_table 0).2.1

/-- The rank-two Hecke module vector. -/
theorem heckeRank_two_iff : heckeRank v = 2 ↔ v = candidate 2 1 := by
  constructor
  · intro eq
    exact heckeRank_injective h (candidate_fixed (by decide) (by decide))
      (eq.trans (rank_table 0).1.symm)
  · rintro rfl
    exact (rank_table 0).1

/-- Proposition 2.1, the degree criterion. When the nonzero entries are
the dimensions of the irreducible representations, the second conjunct
detects noncommutativity of the complexified ring. -/
theorem heckeRank_two_iff_nonlinear :
    heckeRank v = 2 ↔ dualRank v = 7 ∧ ∃ i, 1 < v i := by
  rw [h.heckeRank_two_iff, h.dualRank_seven_iff]
  constructor
  · rintro rfl
    exact ⟨.inr rfl, 2, by decide⟩
  · rintro ⟨eq, i, hi⟩
    rcases eq with rfl | hv
    · exact False.elim (not_lt.mpr ((show ∀ j, candidate 1 1 j ≤ 1 by decide) i) hi)
    · exact hv

/-- Theorem 3.1. Overlap two with the exceptional unit forces the
regular Hecke vector. -/
theorem exceptionalRank_two_iff : exceptionalRank v = 2 ↔ dualRank v = 24 := by
  obtain ⟨i,rfl⟩ := isFixed_iff.mp h
  rw [(rank_table i).2.2, (rank_table i).2.1]
  clear h
  revert i
  decide

/-- Theorem 4.3. The exceptional overlap six leaves two possibilities. -/
theorem exceptionalRank_six_iff :
    exceptionalRank v = 6 ↔ v = candidate 2 0 ∨ v = candidate 1 2 := by
  constructor
  · obtain ⟨i,rfl⟩ := isFixed_iff.mp h
    rw [(rank_table i).2.2]
    intro hi
    have only : ∀ j : Fin 9, ![7,6,5,6,5,4,4,3,2] j = 6 → j = 3 ∨ j = 1 :=
      by decide
    rcases only i hi with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  · rintro (rfl | rfl)
    · exact (rank_table 3).2.2
    · exact (rank_table 1).2.2

/-- The cyclicity bound on label 3 selects the dual of rank eight
in the proof of Theorem 4.3. -/
theorem of_exceptional_six_cyclic (six : exceptionalRank v = 6) (cyclic : v 3 ≤ 1) :
    v = candidate 2 0 ∧ dualRank v = 8 ∧ heckeRank v = 8 := by
  rcases h.exceptionalRank_six_iff.mp six with rfl | rfl
  · exact ⟨rfl, (rank_table 3).2.1, (rank_table 3).1⟩
  · exact False.elim ((show ¬ candidate 1 2 3 ≤ 1 by decide) cyclic)

/-- Theorem 8.3, the overlap of a rank-two module and a rank-four module. -/
theorem overlap_two_four {w : Fin 29 → ℕ} (hw : IsFixed w)
    (two : heckeRank v = 2) (four : heckeRank w = 4) : overlap v w = 6 := by
  rw [h.heckeRank_two_iff.mp two, heckeRank_injective hw
    (show IsFixed (candidate 1 2) from candidate_fixed (by decide) (by decide))
    (four.trans (rank_table 1).1.symm)]
  exact (rank_table 1).2.2

end IsFixed

end CatLib.MoritaClassification
