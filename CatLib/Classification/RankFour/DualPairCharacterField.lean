/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 19:59:36 +08:00
-/
module

public import CatLib.Classification.RankFour.DualPairCharacters
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.Tactic.ComputeDegree

/-! # The real dimension field for the rank-four dual-pair table

The orthogonality relation 1+(c−d)v+(e−f)w=0 eliminates one of the two
real coordinates. The remaining coordinate satisfies a monic quadratic.
Consequently all real character values, signed or unsigned, generate an
extension of degree at most two.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open Polynomial IntermediateField
open scoped IntermediateField

private theorem quadratic_generator {z : ℂ} {s t : ℚ}
    (h : z^2=(s:ℂ)+(t:ℂ)*z) :
    FiniteDimensional ℚ ℚ⟮z⟯ ∧ Module.finrank ℚ ℚ⟮z⟯ ≤ 2 := by
  let P : ℚ[X] := X^2-(C s + C t*X)
  have mon : P.Monic := by apply monic_X_pow_sub; compute_degree; norm_num
  have ev : aeval z P = 0 := by simpa [P] using sub_eq_zero.mpr h
  have alg : IsIntegral ℚ z := ⟨P,mon,ev⟩
  have de : P.natDegree ≤ 2 := by dsimp [P]; compute_degree
  refine ⟨adjoin.finiteDimensional alg, ?_⟩
  rw [adjoin.finrank alg]
  exact (natDegree_le_of_dvd (minpoly.dvd ℚ z ev) mon.ne_zero).trans de

/-- The dual-invariant character field has degree at most two, with no
assumption on the signs of the structure constants. -/
theorem dualPair_character_field (a b c d e f : ℤ) (v w : ℂ)
    (row : ∀ i j : Fin 4, ![1,v,w,w] i * ![1,v,w,w] j =
      ∑ k, (dualPairTable a b c d e f i j k : ℂ) * ![1,v,w,w] k) :
    FiniteDimensional ℚ (adjoin ℚ {v,w}) ∧ Module.finrank ℚ (adjoin ℚ {v,w}) ≤ 2 := by
  have yy := row 1 1
  have xx := row 2 2
  have xz := row 2 3
  norm_num [dualPairTable, Fin.sum_univ_four, Matrix.cons_val] at yy xx xz
  let T : ℚ := c-d
  let A : ℚ := e-f
  have orth : 1+(T:ℂ)*v+(A:ℂ)*w=0 := by
    dsimp [T,A]; push_cast; linear_combination xx-xz
  by_cases nz : A = 0
  · have tn : T ≠ 0 := by intro h; simp [h,nz] at orth
    let r : ℚ := -1/T
    have vval : v = (r:ℂ) := by
      dsimp [r]; push_cast
      apply (eq_div_iff (by exact_mod_cast tn : (T:ℂ) ≠ 0)).mpr
      simp only [nz, Rat.cast_zero, zero_mul, add_zero] at orth
      linear_combination orth
    have rel : w^2 = (((d:ℚ)*r : ℚ):ℂ) + (((e:ℚ)+f:ℚ):ℂ)*w := by
      rw [vval] at xx
      push_cast; linear_combination xx
    have eq : adjoin ℚ {v,w} = ℚ⟮w⟯ := by
      apply le_antisymm
      · apply adjoin_le_iff.mpr
        intro x hx
        rcases hx with rfl|hx
        · rw [vval]; exact (ℚ⟮w⟯).algebraMap_mem r
        · have xv : x = w := hx
          rw [xv]; exact mem_adjoin_simple_self ℚ w
      · exact adjoin_simple_le_iff.mpr (subset_adjoin ℚ _ (by simp))
    rw [eq]
    exact quadratic_generator rel
  · let s : ℚ := -1/A
    let t : ℚ := -T/A
    have wval : w = (s:ℂ)+(t:ℂ)*v := by
      dsimp [s,t]; push_cast
      field_simp [show (A:ℂ) ≠ 0 by exact_mod_cast nz]
      linear_combination orth
    have rel : v^2 = ((1+2*(b:ℚ)*s:ℚ):ℂ) + (((a:ℚ)+2*b*t:ℚ):ℂ)*v := by
      rw [wval] at yy
      push_cast; linear_combination yy
    have eq : adjoin ℚ {v,w} = ℚ⟮v⟯ := by
      apply le_antisymm
      · apply adjoin_le_iff.mpr
        intro x hx
        rcases Set.mem_insert_iff.mp hx with hv|hx
        · rw [hv]; exact mem_adjoin_simple_self ℚ v
        · have xv : x = w := hx
          rw [xv,wval]
          exact (ℚ⟮v⟯).add_mem ((ℚ⟮v⟯).algebraMap_mem s)
            ((ℚ⟮v⟯).mul_mem ((ℚ⟮v⟯).algebraMap_mem t) (mem_adjoin_simple_self ℚ v))
      · exact adjoin_simple_le_iff.mpr (subset_adjoin ℚ _ (by simp))
    rw [eq]
    exact quadratic_generator rel

end CatLib.RankFour
