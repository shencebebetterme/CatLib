/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:47:11 +08:00
-/
module

public import CatLib.Classification.RankFour.AdjointE8.SignedRows
import Mathlib.Tactic.LinearCombination

/-! # Extracting the Fibonacci row from central induction

The diagonal Gram entry for the Fibonacci label is six. Outside the
induced unit, the first twist trace needs at least two central simples:
a single exceptional term would have twist ±1 and force a false equality
of restriction vectors. Thus there is a row with multiplicities 0, 1 in
the first two positions. Its signed orbit contains the Fibonacci row.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.AdjointE8
open scoped ComplexConjugate
set_option maxHeartbeats 800000

/-- The second row of the restriction Gram matrix. -/
def fibGram : Row := ![2,6,7,4]

variable {I : Type*} [Fintype I]

/-- Information about the central restriction matrix needed to locate a
simple central lift of the Fibonacci label. -/
structure Restriction (I : Type*) [Fintype I] where
  p : Character
  row : I → Row
  positive : ∀ i j, 0 ≤ row i j
  gram : ∀ j, ∑ i, row i 1 * row i j = fibGram j
  permutes : ∀ i, ∃ j, shift (row i) = row j ∨ shift (row i) = -row j
  real : ∀ r, conj (p.value r) = p.value r
  twist : I → ℂ
  norm : ∀ i, ‖twist i‖ = 1
  trivial : ∀ i, row i 0 ≠ 0 → twist i = 1
  trace : ∑ i, row i 1 * p.value (row i) * twist i = 0

namespace Restriction
variable (w : Restriction I)

theorem untwisted :
    ∑ i, (w.row i 1 : ℂ) * w.p.value (w.row i) = w.p.value fibGram := by
  have g (j : Fin 4) :
      ∑ i, (w.row i 1 : ℂ) * (w.row i j : ℂ) = (fibGram j : ℂ) := by
    exact_mod_cast w.gram j
  simp only [Character.value,mul_add,← mul_assoc,Finset.sum_add_distrib,
    ← Finset.sum_mul,g]

theorem gram_nonzero : w.p.value fibGram ≠ 0 := by
  intro e
  exact (by decide : fibGram 0 ≠ 0) (congrFun (w.p.value_zero fibGram e) 0)

def Relevant (i : I) := w.row i 0 = 0 ∧ w.row i 1 ≠ 0

private theorem no_correction (i : I) (h : ¬w.Relevant i) :
    (w.row i 1 : ℂ) * w.p.value (w.row i) * w.twist i =
      w.row i 1 * w.p.value (w.row i) := by
  by_cases t : w.row i 0 = 0
  · simp [not_not.mp (fun n => h ⟨t,n⟩)]
  · rw [w.trivial i t,mul_one]

private theorem single_impossible (i : I) (h : w.Relevant i)
    (unique : ∀ j, w.Relevant j → j = i) : False := by
  classical
  let a := (w.row i 1 : ℂ) * w.p.value (w.row i)
  have eq : a * w.twist i - a = -w.p.value fibGram := by
    rw [← w.untwisted,← zero_sub,← w.trace,← Finset.sum_sub_distrib]
    symm
    exact Finset.sum_eq_single i (fun j _ n =>
      sub_eq_zero.mpr (w.no_correction j (fun p => n (unique j p)))) (by simp)
  have nz : a ≠ 0 := by
    intro e
    exact w.gram_nonzero (by simpa [e] using eq.symm)
  have real : conj a = a := by simp [a,w.real]
  have inv : (w.twist i)⁻¹ = w.twist i := by
    have u := congrArg (starRingEnd ℂ) eq
    rw [map_sub,map_mul,map_neg,w.real,real] at u
    rw [Complex.inv_eq_conj (w.norm i)]
    exact mul_left_cancel₀ nz (sub_left_inj.mp (u.trans eq.symm))
  have sq : w.twist i ^ 2 = 1 := by
    rw [pow_two]
    exact (congrArg (· * w.twist i) inv.symm).trans
      (inv_mul_cancel₀ (norm_ne_zero_iff.mp ((w.norm i).trans_ne one_ne_zero)))
  rcases sq_eq_one_iff.mp sq with t|t
  · exact w.gram_nonzero (by simpa [t] using eq.symm)
  · have equal : fibGram = (2*w.row i 1) • w.row i := by
      apply w.p.injective
      rw [t] at eq
      unfold a at eq
      simp only [Character.value,Pi.smul_apply,smul_eq_mul,Int.cast_mul,Int.cast_ofNat] at eq ⊢
      linear_combination eq
    have q := congrFun equal 0
    simp [fibGram,Pi.smul_apply,h.1] at q

/-- Some simple outside the induced unit contains exactly one copy of A. -/
theorem start : ∃ i, w.row i 0 = 0 ∧ w.row i 1 = 1 := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, w.Relevant i := by
    by_contra! p
    apply w.gram_nonzero
    rw [← w.untwisted,← w.trace]
    exact Finset.sum_congr rfl fun i _ => (w.no_correction i (p i)).symm
  by_contra! h
  apply w.single_impossible i hi
  intro j hj
  by_contra ne
  have b : ∑ l ∈ ({j,i} : Finset I), w.row l 1 * w.row l 1 ≤
      ∑ l, w.row l 1 * w.row l 1 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun l _ _ => mul_self_nonneg _)
  rw [Finset.sum_pair ne,w.gram] at b
  change _ ≤ 6 at b
  have f (l : I) (hl : w.Relevant l) : 4 ≤ w.row l 1 * w.row l 1 := by
    have t := h l hl.1
    have u := hl.2
    have r := w.positive l 1
    have g : 2 ≤ w.row l 1 := by omega
    exact mul_le_mul g g (by decide) r
  linarith only [b,f j hj,f i hi]

private theorem step {i : I} (a : w.row i 0 = 0) (b : w.row i 1 = 1) :
    ∃ j, w.row j 0 = 0 ∧ w.row j 1 = 1 ∧
      w.row j 2 = 1 - w.row i 2 + 2*w.row i 3 ∧
      w.row j 3 = 1 - w.row i 2 + w.row i 3 := by
  obtain ⟨j,eq|eq⟩ := w.permutes i
  · have e := congrFun eq 1
    simp only [shift,Matrix.cons_val] at e
    have g := w.positive j 1
    omega
  · have direct (l : Fin 4) : w.row j l = -(shift (w.row i) l) := by simp [eq]
    refine ⟨j,?_⟩
    rw [direct,direct 1,direct 2,direct 3]
    simp only [shift,Matrix.cons_val]
    omega

/-- One of the four successive reads of a nonnegative restriction
matrix is precisely the Fibonacci row. -/
theorem fibonacci : ∃ i, w.row i = ![0,1,0,0] := by
  obtain ⟨i,a,b⟩ := w.start
  obtain ⟨j,c,d,x,y⟩ := w.step a b
  obtain ⟨l,f,g,u,v⟩ := w.step c d
  obtain ⟨m,h,k,s,t⟩ := w.step f g
  have ci := w.positive i 2
  have di := w.positive i 3
  have cj := w.positive j 2
  have dj := w.positive j 3
  have cl := w.positive l 2
  have dl := w.positive l 3
  have cm := w.positive m 2
  have dm := w.positive m 3
  have result (r : I) (q : w.row r 0 = 0) (w₁ : w.row r 1 = 1)
      (w₂ : w.row r 2 = 0 ∧ w.row r 3 = 0) : ∃ i, w.row i = ![0,1,0,0] := by
    refine ⟨r,?_⟩
    funext n
    fin_cases n
    · exact q
    · exact w₁
    · exact w₂.1
    · exact w₂.2
  by_cases e : w.row i 2 = 0 ∧ w.row i 3 = 0
  · exact result i a b e
  by_cases z : w.row j 2 = 0 ∧ w.row j 3 = 0
  · exact result j c d z
  by_cases r : w.row l 2 = 0 ∧ w.row l 3 = 0
  · exact result l f g r
  exact result m h k (by omega)

end Restriction
end CatLib.RankFour.AdjointE8
