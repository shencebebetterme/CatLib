/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:15:58 +08:00
-/
module

public import CatLib.Modular.WZW.EdgeGeometry

/-! # Extracting rank-two suffixes by exchange

The words with both right descents admit a reduced representative
ending with the entire alternating rank-two word. This supplies the
induction step for the word property and for generator transport.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open RootPairing QuantumGroup LieTheory LieTheory.WeylWord
set_option backward.isDefEq.respectTransparency false

variable (t : DynkinType)
local notation "I" => Fin t.rank
local notation "P" => t.rootPairing ℝ
local notation "B" => t.base ℝ

/-- Exchange at the right end shortens the word by one letter. -/
theorem peel (l : List I) (i : I)
    (h : t.nodeValue t.rootTest (t.wordEval l) i < 0) :
    ∃ u, t.wordEval u = t.wordEval l * t.simpleWeyl i ∧ u.length + 1 = l.length := by
  let := Fintype.ofFinite (t.realisation ℝ).idx
  have hn := (t.nodeValue_sign _ _).2.mpr h
  have hn' : ¬ (B).IsPos ((P).weylGroupToPerm (t.wordEval l.reverse)⁻¹ (t.simpleIndex ℝ i)) := by
    rw [wordEval_reverse, inv_inv]
    exact hn
  obtain ⟨u,hu,hlen⟩ := exchange (B) (l.reverse.map (t.simpleIndex ℝ))
    ((B).isPos_of_mem_support (t.simpleIndex ℝ i).property) hn'
  refine ⟨(u.map (t.simpleIndex ℝ).symm).reverse,?_,?_⟩
  · rw [wordEval_reverse, wordEval_unmap, hu]
    change (t.simpleWeyl i * t.wordEval l.reverse)⁻¹ = _
    rw [wordEval_reverse, mul_inv_rev, simpleWeyl_inv, inv_inv]
  · simpa using hlen

/-- Simultaneous extraction of a list of right descents. -/
theorem extract (l m : List I) (h : t.descents (t.wordEval l) m) :
    ∃ u, t.wordEval (u ++ m.reverse) = t.wordEval l ∧ (u ++ m.reverse).length = l.length := by
  induction m generalizing l with
  | nil => exact ⟨l,by simp,by simp⟩
  | cons i m ih =>
    rw [descents] at h
    obtain ⟨v,hv,hv'⟩ := t.peel l i h.1
    obtain ⟨u,hu,hu'⟩ := ih v (by rw [hv]; exact h.2)
    refine ⟨u,?_,?_⟩
    · rw [List.reverse_cons, ← List.append_assoc, wordEval_append, hu, hv, wordEval_singleton,
        mul_assoc, show t.simpleWeyl i * t.simpleWeyl i = 1 by
          nth_rw 1 [← simpleWeyl_inv]; exact inv_mul_cancel _, mul_one]
    · rw [List.reverse_cons, ← List.append_assoc, List.length_append, hu']
      exact hv'

variable {t}
variable {l m : List (Fin t.rank)} {i j : Fin t.rank}

theorem IsReducedWord.replace (h : t.IsReducedWord l) (he : t.wordEval m = t.wordEval l)
    (hl : m.length = l.length) : t.IsReducedWord m :=
  fun a ha => hl.le.trans (h a (ha.trans he))

theorem IsReducedWord.right (h : t.IsReducedWord (l ++ [i])) :
    t.nodeValue t.rootTest (t.wordEval (l ++ [i])) i < 0 := by
  have hp := (t.nodeValue_sign (t.wordEval l) i).1.mp (IsReducedWord.next_pos (m := []) h)
  rw [wordEval_append, wordEval_singleton, nodeValue_step, t.cartan_diag]
  norm_num
  linarith

theorem IsReducedWord.inversions (h : t.IsReducedWord l) :
    weylInversionCount (P) (B) (t.wordEval l) = l.length := by
  let := Fintype.ofFinite (t.realisation ℝ).idx
  obtain ⟨u,e,hu⟩ := shortest (B) (t.wordEval l)
  apply le_antisymm
  · simpa only [wordEval, List.length_map] using inversion_le_length (B) (l.map (t.simpleIndex ℝ))
  · rw [← hu, ← List.length_map (f := (t.simpleIndex ℝ).symm)]
    exact h _ ((t.wordEval_unmap u).trans e)

theorem IsReducedWord.extend (h : t.IsReducedWord l)
    (hp : (B).IsPos (t.nodeImage (t.wordEval l) i)) : t.IsReducedWord (l ++ [i]) := by
  let := Fintype.ofFinite (t.realisation ℝ).idx
  have he : t.IsReducedWord (i :: l.reverse) := by
    intro m hm
    have e := inversion_le_length (B) (m.map (t.simpleIndex ℝ))
    change weylInversionCount (P) (B) (t.wordEval m) ≤ _ at e
    rw [hm, wordEval_cons, length_add (B) (t.simpleIndex ℝ i) _ (by
      rw [wordEval_reverse, inv_inv]; exact hp), h.reverse.inversions, List.length_map] at e
    exact e
  simpa using he.reverse

variable (t) (k : ℕ)
local notation "D" => t.quantumDatum k

theorem extract_braid (l : List I) (hij : i ≠ j)
    (hi : t.nodeValue t.rootTest (t.wordEval l) i < 0)
    (hj : t.nodeValue t.rootTest (t.wordEval l) j < 0) :
    ∃ u, t.wordEval (u ++ (D).braidWord i j) = t.wordEval l ∧
      (u ++ (D).braidWord i j).length = l.length := by
  simpa only [List.reverse_reverse] using
    t.extract l _ (t.descents_braidWord k _ hij hi hj)

variable {t} in
/-- When a reduced word transports one simple root to another, an
alternating block can be peeled off the right without changing length. -/
theorem IsReducedWord.extract_short {p : I} (h : t.IsReducedWord (l ++ [j]))
    (hr : t.nodeImage (t.wordEval (l ++ [j])) i = (t.simpleIndex ℝ p).val) :
    i ≠ j ∧ ∃ u, t.wordEval (u ++ (D).shortWord i j) = t.wordEval (l ++ [j]) ∧
      (u ++ (D).shortWord i j).length = (l ++ [j]).length := by
  have hp : (B).IsPos (t.nodeImage (t.wordEval (l ++ [j])) i) := by
    rw [hr]
    exact (B).isPos_of_mem_support (t.simpleIndex ℝ p).property
  have hij : i ≠ j := by
    rintro rfl
    exact ((t.nodeValue_sign _ _).2.mpr h.right) hp
  have he : t.wordEval ((p :: l) ++ [j]) = t.wordEval ((l ++ [j]) ++ [i]) := by
    rw [List.cons_append, wordEval_cons, wordEval_append _ (l ++ [j]), wordEval_singleton]
    exact (t.nodeImage_conj _ hr).symm
  have hi := h.extend hp
  have hj := hi.replace he (by simp)
  have hneg := hj.right
  rw [he] at hneg
  obtain ⟨u,hu,hs⟩ := t.extract_braid k _ hij hi.right hneg
  rw [Datum.braidWord, ← List.append_assoc, wordEval_append, wordEval_append _ (l ++ [j]),
    mul_right_cancel_iff] at hu
  rw [Datum.braidWord, ← List.append_assoc] at hs
  exact ⟨hij,u,hu,by simpa only [List.length_append, Nat.add_right_cancel_iff] using hs⟩

end CatLib.WZW.DynkinType
