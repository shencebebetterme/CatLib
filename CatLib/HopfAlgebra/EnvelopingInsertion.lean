/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:57:11 +08:00
-/
module

public import CatLib.HopfAlgebra.Enveloping
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.SetTheory.Cardinal.Order

/-! # Ordered words and insertion of Lie generators

For a well-ordered basis of a free Lie-algebra carrier, insert a generator on
the left of a word, moving it past smaller letters with a bracket correction.
The resulting operator increases word length by at most one.
-/

@[expose] public section
noncomputable section
namespace UniversalEnvelopingAlgebra.Ordered

variable {k L I : Type*} [CommRing k] [LieRing L] [LieAlgebra k L]
  [LinearOrder I]

/-- Weakly increasing lists of basis indices. -/
abbrev Word (I : Type*) [LinearOrder I] := {w : List I // w.Pairwise (· ≤ ·)}

/-- The free module on ordered words. -/
abbrev Words (k I : Type*) [Zero k] [LinearOrder I] := Word I →₀ k

/-- A single word with coefficient one. -/
def word (k : Type*) [CommRing k] (w : Word I) : Words k I := Finsupp.single w 1

/-- Words of length at most `n` span the `n`th filtered piece. -/
def piece (k I : Type*) [CommRing k] [LinearOrder I] (n : ℕ) : Submodule k (Words k I) :=
  Finsupp.supported k k {w : Word I | w.val.length ≤ n}

theorem word_mem {w : Word I} {n : ℕ} (h : w.val.length ≤ n) : word k w ∈ piece k I n :=
  Finsupp.single_mem_supported k 1 h

/-- If `i ≤ j`, a word beginning with `j` admits `i` as its next initial letter. -/
theorem prepend {i j : I} {xs : List I} (h : (j :: xs).Pairwise (· ≤ ·)) (hij : i ≤ j) :
    (i :: j :: xs).Pairwise (· ≤ ·) := by
  refine List.pairwise_cons.mpr ⟨?_, h⟩
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact hij
  · exact hij.trans (List.pairwise_cons.mp h |>.1 a ha)

variable (b : Module.Basis I k L)

local instance (priority := high) instWF (J : Type*) [LinearOrder J] [WellFoundedLT J] :
    WellFoundedRelation J := ⟨(· < ·), wellFounded_lt⟩

/-- Insert on the left. In the out-of-order case first insert into the tail,
then reinsert the smaller head. The length guard makes the recursion
well-founded, and is redundant by `insert_mem` below. -/
def insert [WellFoundedLT I] (i : I) (w : Word I) : Words k I :=
  match w with
  | ⟨[], _⟩ => word k ⟨[i], by simp⟩
  | ⟨j :: xs, h⟩ =>
    if hij : i ≤ j then word k ⟨i :: j :: xs, prepend h hij⟩ else
      let tail : Word I := ⟨xs, (List.pairwise_cons.mp h).2⟩
      let step := Finsupp.linearCombination k fun v : Word I =>
        if hv : v.val.length ≤ xs.length + 1 then insert j v else 0
      step (insert i tail) + b.constr k (fun a => insert a tail) ⁅b i, b j⁆
termination_by (w.val.length, i)
decreasing_by
  all_goals simp only [List.length_cons]
  · rcases hv.eq_or_lt with he | hl
    · rw [he]
      exact Prod.Lex.right _ (lt_of_not_ge hij)
    · exact Prod.Lex.left _ _ hl
  · exact Prod.Lex.left _ _ (Nat.lt_succ_self _)
  · exact Prod.Lex.left _ _ (Nat.lt_succ_self _)

theorem piece_mono {n m : ℕ} (h : n ≤ m) : piece k I n ≤ piece k I m := by
  intro v hv
  apply (Finsupp.mem_supported k v).mpr
  intro w hw
  exact le_trans ((Finsupp.mem_supported k v).mp hv hw : w.val.length ≤ n) h

/-- A lexicographically smaller argument for reinserting the previous head. -/
private theorem smaller {i j : I} {n m : ℕ} (hj : j < i) (hn : n ≤ m) :
    Prod.Lex (· < ·) (· < ·) (n, j) (m, i) := by
  rcases hn.eq_or_lt with rfl | hl
  · exact Prod.Lex.right _ hj
  · exact Prod.Lex.left _ _ hl

variable [WellFoundedLT I]

/-- Inserting one letter increases length by at most one. -/
theorem insert_mem (i : I) (w : Word I) : insert b i w ∈ piece k I (w.val.length + 1) := by
  match w with
  | ⟨[], _⟩ =>
    rw [insert]
    exact word_mem le_rfl
  | ⟨j :: xs, h⟩ =>
    rw [insert]
    split
    · exact word_mem le_rfl
    rename_i hij
    let t : Word I := ⟨xs, (List.pairwise_cons.mp h).2⟩
    have ht : insert b i t ∈ piece k I (xs.length + 1) := insert_mem i t
    apply Submodule.add_mem
    · rw [Finsupp.linearCombination_apply, Finsupp.sum]
      apply Submodule.sum_mem
      intro v hv
      have hv' : v.val.length ≤ xs.length + 1 := (Finsupp.mem_supported k _).mp ht hv
      apply Submodule.smul_mem
      rw [dite_eq_left hv']
      exact piece_mono (Nat.succ_le_succ hv') (insert_mem j v)
    · rw [Module.Basis.constr_apply, Finsupp.sum]
      apply Submodule.sum_mem
      intro a _
      exact Submodule.smul_mem _ _ (piece_mono (Nat.le_succ _) (insert_mem a t))
termination_by (w.val.length, i)
decreasing_by
  all_goals try simp only [List.length_cons]
  · exact Prod.Lex.left _ _ (Nat.lt_succ_self _)
  · exact smaller (lt_of_not_ge (by assumption)) hv'
  · exact Prod.Lex.left _ _ (Nat.lt_succ_self _)

/-- Extend insertion linearly in both the Lie element and the word. -/
def action : L →ₗ[k] Module.End k (Words k I) :=
  b.constr k fun i => Finsupp.linearCombination k (insert b i)

theorem action_word (i : I) (w : Word I) :
    action b (b i) (word k w) = insert b i w := by
  rw [action, Module.Basis.constr_basis, word, Finsupp.linearCombination_single, one_smul]

theorem action_word_mem (i : I) (w : Word I) :
    action b (b i) (word k w) ∈ piece k I (w.val.length + 1) := by
  rw [action_word]
  exact insert_mem b i w

/-- Inserting a letter smaller than or equal to the head is simple concatenation. -/
theorem action_prepend (i : I) (w : Word I) (h : (i :: w.val).Pairwise (· ≤ ·)) :
    action b (b i) (word k w) = word k ⟨i :: w.val, h⟩ := by
  rw [action_word]
  obtain ⟨_ | ⟨j, xs⟩, hw⟩ := w
  · rw [insert]
  · rw [insert, dite_eq_left ((List.pairwise_cons.mp h).1 j (List.mem_cons_self ..))]

private theorem action_constr (x : L) (w : Word I) :
    b.constr k (fun a => insert b a w) x = action b x (word k w) := by
  let e := (LinearMap.applyₗ (R := k) (M₂ := Words k I) (word k w)).comp (action b)
  have h : b.constr k (fun a => insert b a w) = e := by
    apply b.ext
    intro i
    rw [Module.Basis.constr_basis]
    exact (action_word b i w).symm
  exact DFunLike.congr_fun h x

/-- The length guard in the recursive definition can be dropped on every
term in the support. This gives the usual insertion rule for an inversion. -/
theorem action_swap {i j : I} (hij : j < i) (w : Word I)
    (h : (j :: w.val).Pairwise (· ≤ ·)) :
    action b (b i) (word k ⟨j :: w.val, h⟩) =
      action b (b j) (action b (b i) (word k w)) + action b ⁅b i, b j⁆ (word k w) := by
  rw [action_word, action_word, insert, dite_eq_right (not_le.mpr hij)]
  change _ + b.constr k (fun a => insert b a w) ⁅b i, b j⁆ = _
  rw [action_constr]
  congr 1
  rw [action, Module.Basis.constr_basis, Finsupp.linearCombination_apply,
    Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum]
  apply Finset.sum_congr rfl
  intro v hv
  have hv' : v.val.length ≤ w.val.length + 1 :=
    (Finsupp.mem_supported k _).mp (insert_mem b i w) hv
  rw [dite_eq_left hv']

end UniversalEnvelopingAlgebra.Ordered
