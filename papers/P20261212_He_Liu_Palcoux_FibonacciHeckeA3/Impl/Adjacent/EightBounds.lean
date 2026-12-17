/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 23:15:57 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.EightGram
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators

/-! # Width and rigidity of the rank-eight mixed Gram

The last six rows of either Gram force two columns and their exact entries.
In the first two rows the remaining equations are the three moments
`∑ a² = 4`, `∑ ab = 4` and `∑ b² = 8`. They allow just six multisets.
The only widths forcing a root column are six and eight, and seven is the
only width allowing two different factors up to permutation.
-/

@[expose] public section
namespace CatLib.MoritaClassification.Actions.Model
open Matrix
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

namespace EightBounds

/-- Columns indexed by the nonzero pairs in the first two rows, then
the two columns supported on the last six rows. Label zero is the root. -/
def column : Fin 10 → Fin 8 → ℤ :=
  ![![1,0,0,0,0,0,0,0], ![1,1,0,0,0,0,0,0], ![1,2,0,0,0,0,0,0],
    ![2,0,0,0,0,0,0,0], ![2,1,0,0,0,0,0,0], ![2,2,0,0,0,0,0,0],
    ![0,1,0,0,0,0,0,0], ![0,2,0,0,0,0,0,0],
    ![0,0,1,0,0,1,1,1], ![0,0,0,1,1,1,1,2]]

/-- Each row lists the multiplicities of the ten possible columns.
The corresponding widths are `4, 6, 7, 7, 8, 10`. -/
def counts : Fin 6 → Fin 10 → ℕ :=
  ![![0,0,0,0,0,1,0,1,1,1],
    ![2,0,2,0,0,0,0,0,1,1],
    ![0,4,0,0,0,0,0,1,1,1],
    ![0,0,0,0,0,1,4,0,1,1],
    ![1,2,1,0,0,0,2,0,1,1],
    ![0,4,0,0,0,0,4,0,1,1]]

/-- A column position consists of its label and its index among copies. -/
abbrev Slots (s : Fin 6) := Σ l, Fin (counts s l)

/-- Canonical factors, one per multiplicity profile. -/
def factor (s : Fin 6) : Matrix (Fin 8) (Slots s) ℤ :=
  Matrix.of fun i j => column j.1 i

variable {J : Type*} [Fintype J]

private theorem sum_labels (p : J → Fin 10) (f : Fin 10 → ℤ) :
    (∑ j, f (p j)) = ∑ i, (Fintype.card {j // p j = i} : ℤ) * f i := by
  rw [← (Equiv.sigmaFiberEquiv p).sum_comp, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  have h (z : {j // p j = i}) : p z.val = i := z.property
  simp [h]

private theorem slots_gram (s : Fin 6) (i k : Fin 8) :
    (factor s * (factor s)ᵀ) i k =
      ∑ l, (counts s l : ℤ) * (column l i * column l k) := by
  simp [Matrix.mul_apply, Fintype.sum_sigma, factor]

private theorem check_gram : ∀ (s : Fin 6) (i k : Fin 8),
    (∑ l, (counts s l : ℤ) * (column l i * column l k)) = r8.leftGram i k := by
  decide +kernel

/-- Every listed factor gives the desired Gram, with no zero columns. -/
theorem realizes (s : Fin 6) :
    (∀ i j, 0 ≤ factor s i j) ∧ factor s * (factor s)ᵀ = r8.leftGram ∧
    ∀ j, ∃ i, factor s i j ≠ 0 := by
  have nn : ∀ l i, 0 ≤ column l i := by decide
  have nz : ∀ l, ∃ i, column l i ≠ 0 := by decide
  exact ⟨fun i j => nn j.1 i, Matrix.ext fun i k =>
    (slots_gram s i k).trans (check_gram s i k), fun j => nz j.1⟩

private theorem corners : ∀ (a b : Fin 3) (c d : Fin 2),
    ((a.val : ℤ) * c.val = 0) → ((a.val : ℤ) * d.val = 0) →
    ((b.val : ℤ) * c.val = 0) → ((b.val : ℤ) * d.val = 0) →
    ((c.val : ℤ) * d.val = 0) →
    (a.val ≠ 0 ∨ b.val ≠ 0 ∨ c.val ≠ 0 ∨ d.val ≠ 0) →
    ∃ l, column l 0 = a.val ∧ column l 1 = b.val ∧
      column l 2 = c.val ∧ column l 3 = d.val := by decide +kernel

private theorem labels (F : Matrix (Fin 8) J ℤ) (nn : ∀ i j, 0 ≤ F i j)
    (gram : F * Fᵀ = r8.leftGram) (dom : ∀ j, ∃ i, F i j ≠ 0) :
    ∃ p : J → Fin 10, ∀ i j, F i j = column (p j) i := by
  have g (i k : Fin 8) : F i ⬝ᵥ F k = r8.leftGram i k :=
    congrArg (fun M : Matrix (Fin 8) (Fin 8) ℤ => M i k) gram
  have four : F 4 = F 3 := by
    apply sub_eq_zero.mp
    apply dotProduct_self_eq_zero.mp
    simp only [sub_dotProduct, dotProduct_sub, g]
    decide +kernel
  have five : F 5 = F 2 + F 3 := by
    apply sub_eq_zero.mp
    apply dotProduct_self_eq_zero.mp
    simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add, g]
    decide +kernel
  have six : F 6 = F 5 := by
    apply sub_eq_zero.mp
    apply dotProduct_self_eq_zero.mp
    simp only [sub_dotProduct, dotProduct_sub, g]
    decide +kernel
  have seven : F 7 = F 5 + F 3 := by
    apply sub_eq_zero.mp
    apply dotProduct_self_eq_zero.mp
    simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add, g]
    decide +kernel
  have entry (i k : Fin 8) (j : J) : F i j * F k j ≤ r8.leftGram i k :=
    (Finset.single_le_sum (f := fun l => F i l * F k l)
      (fun l _ => mul_nonneg (nn i l) (nn k l)) (Finset.mem_univ j)).trans_eq (g i k)
  have sel (j : J) : ∃ l, ∀ i, F i j = column l i := by
    have small (i : Fin 8) (d : ℕ) (h : r8.leftGram i i < (d : ℤ) * d) :
        ∃ a : Fin d, F i j = (a.val : ℤ) := by
      have nz := nn i j
      have lt : F i j < d := by nlinarith [entry i i j]
      exact ⟨⟨(F i j).toNat, by omega⟩, by simp [Int.toNat_of_nonneg nz]⟩
    obtain ⟨a,ha⟩ := small 0 3 (by decide +kernel)
    obtain ⟨b,hb⟩ := small 1 3 (by decide +kernel)
    obtain ⟨c,hc⟩ := small 2 2 (by decide +kernel)
    obtain ⟨d,hd⟩ := small 3 2 (by decide +kernel)
    have zero (i k : Fin 8) (h : r8.leftGram i k = 0) : F i j * F k j = 0 :=
      le_antisymm ((entry i k j).trans_eq h) (mul_nonneg (nn i j) (nn k j))
    have nz : a.val ≠ 0 ∨ b.val ≠ 0 ∨ c.val ≠ 0 ∨ d.val ≠ 0 := by
      by_contra! bad
      obtain ⟨i,hi⟩ := dom j
      fin_cases i <;> simp [four,six,seven,five,ha,hb,hc,hd,bad.1,bad.2.1,bad.2.2.1,bad.2.2.2] at hi
    obtain ⟨l,l₀,l₁,l₂,l₃⟩ := corners a b c d
      (by rw [← ha, ← hc]; exact zero 0 2 (by decide +kernel))
      (by rw [← ha, ← hd]; exact zero 0 3 (by decide +kernel))
      (by rw [← hb, ← hc]; exact zero 1 2 (by decide +kernel))
      (by rw [← hb, ← hd]; exact zero 1 3 (by decide +kernel))
      (by rw [← hc, ← hd]; exact zero 2 3 (by decide +kernel)) nz
    have deps : ∀ l, column l 4 = column l 3 ∧ column l 5 = column l 2 + column l 3 ∧
        column l 6 = column l 5 ∧ column l 7 = column l 5 + column l 3 := by decide
    obtain ⟨l₄,l₅,l₆,l₇⟩ := deps l
    refine ⟨l, fun i => ?_⟩
    fin_cases i <;> simp [four,six,seven,five,ha,hb,hc,hd,l₀,l₁,l₂,l₃,l₄,l₅,l₆,l₇]
  choose p hp using sel
  exact ⟨p, fun i j => hp j i⟩

private theorem solve (n : Fin 10 → ℕ)
    (aa : n 0 + n 1 + n 2 + 4 * (n 3 + n 4 + n 5) = 4)
    (ab : n 1 + 2 * n 2 + 2 * n 4 + 4 * n 5 = 4)
    (bb : n 1 + 4 * n 2 + n 4 + 4 * n 5 + n 6 + 4 * n 7 = 8)
    (u : n 8 = 1) (v : n 9 = 1) : ∃ s, n = counts s := by
  have h : n 3 = 0 ∧ n 4 = 0 := by omega
  by_cases k : n 5 = 1
  · by_cases l : n 7 = 1
    · exact ⟨0, by ext i; fin_cases i <;> simp [counts] <;> omega⟩
    · exact ⟨3, by ext i; fin_cases i <;> simp [counts] <;> omega⟩
  · by_cases m : n 2 = 0
    · by_cases l : n 7 = 1
      · exact ⟨2, by ext i; fin_cases i <;> simp [counts] <;> omega⟩
      · exact ⟨5, by ext i; fin_cases i <;> simp [counts] <;> omega⟩
    · by_cases l : n 2 = 1
      · exact ⟨4, by ext i; fin_cases i <;> simp [counts] <;> omega⟩
      · exact ⟨1, by ext i; fin_cases i <;> simp [counts] <;> omega⟩

private theorem histogram (p : J → Fin 10) (F : Matrix (Fin 8) J ℤ)
    (h : ∀ i j, F i j = column (p j) i) (gram : F * Fᵀ = r8.leftGram) :
    ∃ s, (fun l => Fintype.card {j // p j = l}) = counts s := by
  let n (l : Fin 10) := Fintype.card {j // p j = l}
  have eq (i k : Fin 8) : (∑ l, (n l : ℤ) * (column l i * column l k)) = r8.leftGram i k := by
    rw [← sum_labels p (fun l => column l i * column l k)]
    have q := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℤ => M i k) gram
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, h] using q
  have aa : (∑ l, (n l : ℤ) * (column l 0 * column l 0)) = 4 := (eq 0 0).trans (by decide +kernel)
  have ab : (∑ l, (n l : ℤ) * (column l 0 * column l 1)) = 4 := (eq 0 1).trans (by decide +kernel)
  have bb : (∑ l, (n l : ℤ) * (column l 1 * column l 1)) = 8 := (eq 1 1).trans (by decide +kernel)
  have u : (∑ l, (n l : ℤ) * (column l 2 * column l 2)) = 1 := (eq 2 2).trans (by decide +kernel)
  have v : (∑ l, (n l : ℤ) * (column l 3 * column l 3)) = 1 := (eq 3 3).trans (by decide +kernel)
  norm_num [Fin.sum_univ_succ, column] at aa ab bb u v
  apply solve n <;> omega

/-- Any nonnegative integral factor with no zero columns is a column
permutation of one of the six displayed factors. -/
theorem classify (F : Matrix (Fin 8) J ℤ) (nn : ∀ i j, 0 ≤ F i j)
    (gram : F * Fᵀ = r8.leftGram) (dom : ∀ j, ∃ i, F i j ≠ 0) :
    ∃ (s : Fin 6) (e : J ≃ Slots s), ∀ i j, F i j = factor s i (e j) := by
  obtain ⟨p,h⟩ := labels F nn gram dom
  obtain ⟨s,hs⟩ := histogram p F h gram
  let e (l : Fin 10) := Fintype.equivFinOfCardEq (α := {j // p j = l}) (congrFun hs l)
  exact ⟨s, (Equiv.sigmaFiberEquiv p).symm.trans (Equiv.sigmaCongrRight e), h⟩

/-- Number of columns in the profile indexed by `s`. -/
def width : Fin 6 → ℕ := ![4, 6, 7, 7, 8, 10]

theorem card_slots (s : Fin 6) : Fintype.card (Slots s) = width s := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  revert s
  decide +kernel

private theorem copies (s : Fin 6) (l : Fin 10) :
    Fintype.card {j : Slots s // j.1 = l} = counts s l := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_sigma]
  rw [Finset.sum_eq_single l]
  · simp
  · intro k _ ne
    simp [ne]
  · simp

private theorem double (s : Fin 6) :
    (∃ j, factor s 0 j = 2) ↔ s = 0 ∨ s = 3 := by
  have test : ∀ s : Fin 6, (∃ l, 0 < counts s l ∧ column l 0 = 2) ↔ s = 0 ∨ s = 3 :=
    by decide +kernel
  rw [← test]
  exact ⟨fun ⟨j,h⟩ => ⟨j.1, Nat.zero_lt_of_lt j.2.isLt, h⟩,
    fun ⟨l,n,h⟩ => ⟨⟨l, ⟨0,n⟩⟩,h⟩⟩

private theorem root_copies (s : Fin 6) (F : Matrix (Fin 8) J ℤ) (e : J ≃ Slots s)
    (h : ∀ i j, F i j = factor s i (e j)) :
    Fintype.card {j // ∀ i, F i j = if i = 0 then 1 else 0} = counts s 0 := by
  have root : ∀ l, (∀ i, column l i = if i = 0 then 1 else 0) ↔ l = 0 := by decide
  refine (Fintype.card_congr (Equiv.subtypeEquiv e ?_)).trans (copies s 0)
  intro j
  simp only [h]
  exact root (e j).1

/-- The allowed pairs of width and root multiplicity. -/
def Allowed (n m : ℕ) : Prop :=
  ((n = 4 ∨ n = 7 ∨ n = 10) ∧ m = 0) ∨ (n = 6 ∧ m = 2) ∨ (n = 8 ∧ m = 1)

private theorem allowed (s : Fin 6) : Allowed (width s) (counts s 0) := by
  unfold Allowed
  revert s
  decide

private theorem root_count (F : Matrix (Fin 8) J ℤ) (nn : ∀ i j, 0 ≤ F i j)
    (gram : F * Fᵀ = r8.leftGram) (dom : ∀ j, ∃ i, F i j ≠ 0) :
    Allowed (Fintype.card J) (Fintype.card {j // ∀ i, F i j = if i = 0 then 1 else 0}) := by
  obtain ⟨s,e,h⟩ := classify F nn gram dom
  rw [Fintype.card_congr e, card_slots, root_copies s F e h]
  exact allowed s

variable {K : Type*} [Fintype K]

private theorem equiv_of_width (F : Matrix (Fin 8) J ℤ) (G : Matrix (Fin 8) K ℤ)
    (nn : ∀ i j, 0 ≤ F i j) (nn' : ∀ i j, 0 ≤ G i j)
    (gram : F * Fᵀ = r8.leftGram) (gram' : G * Gᵀ = r8.leftGram)
    (dom : ∀ j, ∃ i, F i j ≠ 0) (dom' : ∀ j, ∃ i, G i j ≠ 0)
    (eq : Fintype.card J = Fintype.card K)
    (seven : Fintype.card J = 7 → ((∃ j, F 0 j = 2) ↔ ∃ j, G 0 j = 2)) :
    ∃ e : J ≃ K, ∀ i j, F i j = G i (e j) := by
  obtain ⟨s,e,h⟩ := classify F nn gram dom
  obtain ⟨t,f,k⟩ := classify G nn' gram' dom'
  rw [Fintype.card_congr e, card_slots, Fintype.card_congr f, card_slots] at eq
  rw [Fintype.card_congr e, card_slots] at seven
  have distinct : ∀ a b, width a = width b →
      (width a = 7 → (a = 0 ∨ a = 3 ↔ b = 0 ∨ b = 3)) → a = b := by decide
  have same : s = t := by
    apply distinct s t eq
    intro w
    rw [← double, ← double]
    exact (e.exists_congr (p := fun j => F 0 j = 2)
      (q := fun l => factor s 0 l = 2) (fun j => by rw [h])).symm.trans
      ((seven w).trans (f.exists_congr (fun j => by rw [k])))
  subst t
  refine ⟨e.trans f.symm, fun i j => ?_⟩
  rw [h,k]
  simp

private theorem same_gram : r8'.leftGram = r8.leftGram := by
  apply Matrix.ext
  decide +kernel

end EightBounds

open EightBounds

variable {J K : Type*} [Fintype J] [Fintype K]

private theorem cases_eight (r : Model) (rank : r.rank = 8) : r = r8 ∨ r = r8' := by
  cases r <;> first | contradiction | exact Or.inl rfl | exact Or.inr rfl

/-- For either marking the width fixes the number of standard basis
columns at the root. Width six gives two, and width eight gives one. -/
theorem root_count_eight (r : Model) (rank : r.rank = 8)
    (F : Matrix (Fin r.rank) J ℤ) (nn : ∀ i j, 0 ≤ F i j)
    (gram : F * Fᵀ = r.leftGram) (dom : ∀ j, ∃ i, F i j ≠ 0) :
    Allowed (Fintype.card J)
      (Fintype.card {j // ∀ i, F i j = if i = r.root then 1 else 0}) := by
  rcases cases_eight r rank with rfl | rfl
  · exact root_count F nn gram dom
  · exact root_count F nn (gram.trans same_gram) dom

/-- The sharp replacement of the eight-column hypothesis, valid for both
actions. A lower bound alone is insufficient because width ten occurs. -/
theorem root_column_eight_iff (r : Model) (rank : r.rank = 8)
    (F : Matrix (Fin r.rank) J ℤ) (nn : ∀ i j, 0 ≤ F i j)
    (gram : F * Fᵀ = r.leftGram) (dom : ∀ j, ∃ i, F i j ≠ 0) :
    (∃ j, ∀ i, F i j = if i = r.root then 1 else 0) ↔
      Fintype.card J = 6 ∨ Fintype.card J = 8 := by
  have h := root_count_eight r rank F nn gram dom
  rw [← nonempty_subtype, ← Fintype.card_pos_iff]
  unfold Allowed at h
  omega

/-- A pair of nonnegative integral factors without zero columns is equivalent
precisely when the widths agree and, at width seven, the root rows agree
on whether an entry two occurs. -/
theorem factor_equiv_eight_iff (r : Model) (rank : r.rank = 8)
    (F : Matrix (Fin r.rank) J ℤ) (G : Matrix (Fin r.rank) K ℤ)
    (nn : ∀ i j, 0 ≤ F i j) (nn' : ∀ i j, 0 ≤ G i j)
    (gram : F * Fᵀ = r.leftGram) (gram' : G * Gᵀ = r.leftGram)
    (dom : ∀ j, ∃ i, F i j ≠ 0) (dom' : ∀ j, ∃ i, G i j ≠ 0) :
    (∃ e : J ≃ K, ∀ i j, F i j = G i (e j)) ↔
      Fintype.card J = Fintype.card K ∧ (Fintype.card J = 7 →
        ((∃ j, F r.root j = 2) ↔ ∃ j, G r.root j = 2)) := by
  constructor
  · rintro ⟨e,h⟩
    exact ⟨Fintype.card_congr e, fun _ => e.exists_congr fun j => by rw [h]⟩
  · rintro ⟨eq,seven⟩
    rcases cases_eight r rank with rfl | rfl
    · exact equiv_of_width F G nn nn' gram gram' dom dom' eq seven
    · exact equiv_of_width F G nn nn' (gram.trans same_gram) (gram'.trans same_gram)
        dom dom' eq seven

/-- In particular, the overlap width eight determines the entire factor
up to relabeling. The same holds at every width other than seven. -/
theorem unique_factor_eight (r : Model) (rank : r.rank = 8)
    (F : Matrix (Fin r.rank) J ℤ) (G : Matrix (Fin r.rank) K ℤ)
    (nn : ∀ i j, 0 ≤ F i j) (nn' : ∀ i j, 0 ≤ G i j)
    (gram : F * Fᵀ = r.leftGram) (gram' : G * Gᵀ = r.leftGram)
    (dom : ∀ j, ∃ i, F i j ≠ 0) (dom' : ∀ j, ∃ i, G i j ≠ 0)
    (eq : Fintype.card J = Fintype.card K) (ne : Fintype.card J ≠ 7) :
    ∃ e : J ≃ K, ∀ i j, F i j = G i (e j) :=
  (factor_equiv_eight_iff r rank F G nn nn' gram gram' dom dom').mpr
    ⟨eq, fun h => (ne h).elim⟩

/-- Every allowed pair is attained by a matrix with exactly the stated
width and no zero columns. The widths four, seven and ten therefore give
actual counterexamples to an unconditional Gram criterion. -/
theorem factor_exists_eight_iff (r : Model) (rank : r.rank = 8) (n m : ℕ) :
    (∃ F : Matrix (Fin r.rank) (Fin n) ℤ, (∀ i j, 0 ≤ F i j) ∧
      F * Fᵀ = r.leftGram ∧ (∀ j, ∃ i, F i j ≠ 0) ∧
      Fintype.card {j // ∀ i, F i j = if i = r.root then 1 else 0} = m) ↔
    Allowed n m := by
  constructor
  · rintro ⟨F,nn,g,dom,rfl⟩
    simpa only [Fintype.card_fin] using root_count_eight r rank F nn g dom
  · intro h
    have ex : ∃ s, n = width s ∧ m = counts s 0 := by
      rcases h with ⟨rfl|rfl|rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
    obtain ⟨s,rfl,rfl⟩ := ex
    let e : Fin (width s) ≃ Slots s :=
      Fintype.equivOfCardEq ((Fintype.card_fin _).trans (card_slots s).symm)
    let F : Matrix (Fin 8) (Fin (width s)) ℤ := Matrix.of fun i j => factor s i (e j)
    obtain ⟨pos,gram,dom⟩ := realizes s
    have g : F * Fᵀ = r8.leftGram := by
      rw [← gram]
      ext i k
      exact e.sum_comp (fun j => factor s i j * factor s k j)
    have c := root_copies s F e (fun _ _ => rfl)
    rcases cases_eight r rank with rfl | rfl
    · exact ⟨F,fun i j => pos i (e j),g,fun j => dom (e j),c⟩
    · exact ⟨F,fun i j => pos i (e j),g.trans same_gram.symm,fun j => dom (e j),c⟩

/-- Both choices in the exceptional width-seven case occur, and no
permutation of columns identifies them. -/
theorem seven_inequivalent :
    ¬ ∃ e : Slots 2 ≃ Slots 3, ∀ i j, factor 2 i j = factor 3 i (e j) := by
  rintro ⟨e,h⟩
  obtain ⟨j,hj⟩ := (double 3).mpr (by decide)
  have hx : ∃ j, factor 2 0 j = 2 := ⟨e.symm j, by rw [h, e.apply_symm_apply, hj]⟩
  exact (by decide : ¬ ((2 : Fin 6) = 0 ∨ (2 : Fin 6) = 3)) ((double 2).mp hx)

end CatLib.MoritaClassification.Actions.Model
