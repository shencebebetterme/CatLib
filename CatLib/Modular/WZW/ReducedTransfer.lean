/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:18:02 +08:00
-/
module

public import CatLib.Modular.WZW.BraidReduction
public import CatLib.HopfAlgebra.Quantum.WeylSingleEdge

/-! # Independence of reduced words and transport of simple generators

From the braid equations on pairs of nodes, any two shortest expressions
of a Weyl group element induce equal quantum Weyl operators. The proof
removes a common final letter, or extracts the rank-two suffix associated
to both last letters. A second induction reduces transport of a simple
root to the shorter rank-two words.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open RootPairing QuantumGroup QuantumGroup.Lusztig WeightModule WeightModule.Weyl
set_option backward.isDefEq.respectTransparency false

variable {t : DynkinType} {k : ℕ}
local notation "I" => Fin t.rank
local notation "D" => t.quantumDatum k
local notation "P" => t.rootPairing ℝ

variable (k) in
/-- Reduced expressions with the same value differ only by braid moves.
The statement tests this against any function respecting concatenation
and the rank-two braid equations. -/
theorem reduced_independence {A : Type*} [Mul A] (F : List I → A)
    (hF : ∀ l m, F (l ++ m) = F l * F m)
    (hb : ∀ i j : I, i ≠ j → F ((D).braidWord i j) = F ((D).braidWord j i))
    {l m : List I} (hl : t.IsReducedWord l) (hm : t.IsReducedWord m)
    (he : t.wordEval m = t.wordEval l) : F l = F m := by
  suffices h : ∀ n, ∀ l m : List I, t.IsReducedWord l → t.IsReducedWord m →
      t.wordEval m = t.wordEval l → l.length ≤ n → F l = F m from h _ l m hl hm he le_rfl
  clear l m hl hm he
  intro n
  induction n with
  | zero =>
    intro l m hl hm he hn
    have h := (hm l he.symm).trans hn
    rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn),
      List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)]
  | succ n ih =>
    have last {l m : List I} {i : I}
        (hl : t.IsReducedWord (l ++ [i])) (hm : t.IsReducedWord (m ++ [i]))
        (he : t.wordEval (m ++ [i]) = t.wordEval (l ++ [i])) (hn : l.length ≤ n) :
        F (l ++ [i]) = F (m ++ [i]) := by
      rw [wordEval_append, wordEval_append, mul_right_cancel_iff] at he
      rw [hF, hF, ih l m hl.prefix hm.prefix he hn]
    intro l m hl hm he hn
    have hlen := le_antisymm (hm l he.symm) (hl m he)
    cases l using List.reverseRecOn with
    | nil => rw [List.length_eq_zero_iff.mp hlen]
    | append_singleton l i =>
      cases m using List.reverseRecOn with
      | nil => simp at hlen
      | append_singleton m j =>
        simp only [List.length_append, List.length_singleton] at hn hlen
        by_cases hij : i = j
        · subst j
          exact last hl hm he (by omega)
        have hj := hm.right
        rw [he] at hj
        obtain ⟨u,hu,hu'⟩ := t.extract_braid k _ hij hl.right hj
        have hv : t.wordEval (u ++ (D).braidWord j i) = t.wordEval (m ++ [j]) := by
          rw [he, ← hu, wordEval_append, wordEval_append, ← t.wordEval_braidWord k hij]
        have hv' : (u ++ (D).braidWord j i).length = (m ++ [j]).length := by
          rw [List.length_append, (D).braidWord_swap i j, List.length_cons]
          rw [List.length_append, Datum.braidWord, List.length_append, List.length_singleton] at hu'
          simp only [List.length_append, List.length_singleton] at hu' ⊢
          omega
        have h₁ : F (l ++ [i]) = F (u ++ (D).braidWord i j) := by
          rw [Datum.braidWord, ← List.append_assoc] at hu hu' ⊢
          exact last hl (hl.replace hu hu') hu (by omega)
        have h₂ : F (m ++ [j]) = F (u ++ (D).braidWord j i) := by
          rw [Datum.braidWord, ← List.append_assoc] at hv hv' ⊢
          exact last hm (hm.replace hv hv') hv (by omega)
        rw [h₁, h₂, hF, hF, hb i j hij]

/-- Rank-two checks for a single module. -/
def EdgeTransfers {X : WeightModule (D)} (hX : X.HasIntegralWeights) : Prop :=
  ∀ i j : I, i ≠ j → Transfers hX ((D).shortWord i j) i ((D).edgeOpposite i j)

variable {X : WeightModule (t.quantumDatum k)}
variable {hX : X.HasIntegralWeights}

theorem word_eq_of_reduced (h : EdgeTransfers (t := t) (k := k) hX)
    {l m : List I} (hl : t.IsReducedWord l) (hm : t.IsReducedWord m)
    (he : t.wordEval m = t.wordEval l) : word X hX l = word X hX m :=
  reduced_independence k (word X hX) (fun l m => word_append X hX l m)
    (fun i j hij => (h i j hij).braid hij (t.edge_bound k hij)) hl hm he

theorem transfers_of_reduced (h : EdgeTransfers (t := t) (k := k) hX) {l : List I} (hl : t.IsReducedWord l)
    {i p : I} (hr : t.nodeImage (t.wordEval l) i = (t.simpleIndex ℝ p).val) :
    Transfers hX l i p := by
  suffices g : ∀ n, ∀ l : List I, ∀ i p : I, t.IsReducedWord l →
      t.nodeImage (t.wordEval l) i = (t.simpleIndex ℝ p).val → l.length ≤ n →
      Transfers hX l i p from g _ l i p hl hr le_rfl
  clear l i p hl hr
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro l i p hl hr hn
    cases l using List.reverseRecOn with
    | nil =>
      rw [wordEval_nil, nodeImage_one] at hr
      obtain rfl := (t.simpleIndex ℝ).injective (Subtype.ext hr)
      exact Transfers.nil hX _
    | append_singleton l j =>
      obtain ⟨hij,u,hu,hs⟩ := hl.extract_short k hr
      have hur := hl.replace hu hs
      have hsmall : u.length < n := by
        have hp := List.length_pos_iff.mpr ((D).shortWord_ne_nil i j)
        rw [List.length_append] at hs
        omega
      have hi := ih _ hsmall u ((D).edgeOpposite i j) p hur.prefix (by
        rw [← hu, wordEval_append, nodeImage_mul, nodeImage_shortWord _ k hij] at hr
        exact hr) le_rfl
      intro s m
      rw [word_eq_of_reduced h hl hur hu]
      exact (hi.append (h i j hij)) s m

theorem edgeTransfers_of_simply_laced (hl : t.lacing = 1) (hX : X.HasIntegralWeights) :
    EdgeTransfers hX := by
  intro i j hij
  apply Transfers.of_simply_laced hX hij
  have h := (D).symm i j
  have hd (a : I) : (D).d a = 1 := by
    change t.d a = 1
    exact (t.d_eq_one_or_lacing a).elim id (·.trans hl)
  rw [hd, hd, Nat.cast_one, one_mul, one_mul] at h
  have e := t.edge_bound k hij
  rw [h] at e ⊢
  have hs : -1 ≤ (D).A j i := by
    by_contra! hh
    have := (D).offDiag_nonpos j i (Ne.symm hij)
    nlinarith [show (D).A j i ≤ -2 by omega]
  nlinarith [(D).offDiag_nonpos j i (Ne.symm hij)]
end CatLib.WZW.DynkinType
