/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:06:00 +08:00
-/
module

public import CatLib.Modular.WZW.Longest
public import CatLib.LieTheory.RootSystem.InversionLength

/-! # Reduced words on the nodes of the Dynkin diagram

Choose a shortest expression for the opposition element in the actual
Weyl group. Every prefix sends the simple root at the next letter to
a positive root, by exchange. The number of letters is the number of
positive roots.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open RootPairing LieTheory LieTheory.WeylWord
set_option backward.isDefEq.respectTransparency false

variable (t : DynkinType)
local notation "P" => t.rootPairing ℝ
local notation "B" => t.base ℝ
local notation "I" => Fin t.rank

/-- Evaluate a word on the original Dynkin node numbering. -/
def wordEval (l : List I) : (P).weylGroup := eval (B) (l.map (t.simpleIndex ℝ))

@[simp] theorem wordEval_nil : t.wordEval [] = 1 := rfl

theorem wordEval_cons (i : I) (l : List I) :
    t.wordEval (i :: l) = weylGroup.ofIdx (P) (t.simpleIndex ℝ i) * t.wordEval l := rfl

theorem wordEval_append (l m : List I) :
    t.wordEval (l ++ m) = t.wordEval l * t.wordEval m := by
  simp [wordEval, eval]

theorem wordEval_reverse (l : List I) : t.wordEval l.reverse = (t.wordEval l)⁻¹ := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have h : (weylGroup.ofIdx (P) (t.simpleIndex ℝ i))⁻¹ =
        weylGroup.ofIdx (P) (t.simpleIndex ℝ i) :=
      Subtype.ext (RootPairing.Equiv.reflection_inv _ _)
    rw [List.reverse_cons, wordEval_append, ih, wordEval_cons, wordEval_cons, wordEval_nil,
      mul_one, mul_inv_rev, h]

theorem wordEval_unmap (l : List (B).support) :
    t.wordEval (l.map (t.simpleIndex ℝ).symm) = eval (B) l := by
  simp [wordEval, Function.comp_def]

/-- Minimality with respect to the actual Weyl group action. -/
def IsReducedWord (l : List I) : Prop :=
  ∀ m, t.wordEval m = t.wordEval l → l.length ≤ m.length

variable {t}

theorem IsReducedWord.prefix {l m : List I} (h : t.IsReducedWord (l ++ m)) :
    t.IsReducedWord l := by
  intro u hu
  simpa using h (u ++ m) (by rw [wordEval_append, wordEval_append, hu])

theorem IsReducedWord.reverse {l : List I} (h : t.IsReducedWord l) :
    t.IsReducedWord l.reverse := by
  intro u hu
  simpa using h u.reverse (by rw [wordEval_reverse, hu, wordEval_reverse, inv_inv])

theorem IsReducedWord.next_pos {l m : List I} {i : I}
    (h : t.IsReducedWord (l ++ i :: m)) :
    (B).IsPos ((P).weylGroupToPerm (t.wordEval l) (t.simpleIndex ℝ i)) := by
  let := Fintype.ofFinite (t.realisation ℝ).idx
  have hr : t.IsReducedWord (i :: l.reverse) := by
    have h' : t.IsReducedWord ((l ++ [i]) ++ m) := by simpa
    simpa using h'.prefix.reverse
  by_contra hn
  have hn' : ¬ (B).IsPos ((P).weylGroupToPerm (t.wordEval l.reverse)⁻¹ (t.simpleIndex ℝ i)) := by
    rwa [wordEval_reverse, inv_inv]
  obtain ⟨u,hu,hlen⟩ := exchange (B) (l.reverse.map (t.simpleIndex ℝ))
    ((B).isPos_of_mem_support (t.simpleIndex ℝ i).property) hn'
  have hle := hr (u.map (t.simpleIndex ℝ).symm) (by rw [wordEval_unmap, hu]; rfl)
  rw [List.length_cons, List.length_map] at hle
  rw [List.length_map] at hlen
  omega

variable (t)

theorem longest_smul_weylVector [Fintype (t.realisation ℝ).idx] :
    t.weylEquiv.symm t.longest • LieTheory.weylVector (P) (B) =
      -LieTheory.weylVector (P) (B) := by
  apply (LinearMap.IsPerfPair.bijective_left (P).toLinearMap).injective
  apply LinearMap.ext
  intro x
  rw [← t.weylEquiv_rho 0, MulEquiv.apply_symm_apply, map_neg, LinearMap.neg_apply,
    ← t.shifted_vacuum_form 0, Weight.shifted_vacuum, t.longest_weylVector,
    LinearMap.map_neg₂]

theorem longest_negates_roots (i : (t.realisation ℝ).idx) (hi : (B).IsPos i) :
    ¬ (B).IsPos ((P).weylGroupToPerm (t.weylEquiv.symm t.longest) i) := by
  let := Fintype.ofFinite (t.realisation ℝ).idx
  let w := t.weylEquiv.symm t.longest
  have he : (P).coroot' ((P).weylGroupToPerm w i) (w • LieTheory.weylVector (P) (B)) =
      (P).coroot' i (LieTheory.weylVector (P) (B)) := w.val.coroot'_weightEquiv i _
  rw [show w • LieTheory.weylVector (P) (B) = _ from t.longest_smul_weylVector, map_neg] at he
  rw [(rho_sign (B) _).2]
  exact neg_pos.mp (he.symm ▸ rho_pos (B) hi)

theorem longest_inversions :
    weylInversionCount (P) (B) (t.weylEquiv.symm t.longest) = t.positiveCount := by
  unfold weylInversionCount positiveCount
  congr 1
  exact Set.ext fun i => ⟨And.left, fun hi => ⟨hi,t.longest_negates_roots i hi⟩⟩

/-- A reduced expression for the longest element, in Dynkin node indices. -/
def longestWord : List I :=
  letI := Fintype.ofFinite (t.realisation ℝ).idx
  (shortest (B) (t.weylEquiv.symm t.longest)).choose.map (t.simpleIndex ℝ).symm

theorem longestWord_eval : t.wordEval t.longestWord = t.weylEquiv.symm t.longest := by
  let := Fintype.ofFinite (t.realisation ℝ).idx
  rw [longestWord, wordEval_unmap]
  exact (shortest (B) (t.weylEquiv.symm t.longest)).choose_spec.1

theorem longestWord_length : t.longestWord.length = t.positiveCount := by
  let := Fintype.ofFinite (t.realisation ℝ).idx
  rw [longestWord, List.length_map]
  exact (shortest (B) (t.weylEquiv.symm t.longest)).choose_spec.2.trans t.longest_inversions

theorem longestWord_reduced : t.IsReducedWord t.longestWord := by
  let := Fintype.ofFinite (t.realisation ℝ).idx
  intro m hm
  have e := inversion_le_length (B) (m.map (t.simpleIndex ℝ))
  change weylInversionCount (P) (B) (t.wordEval m) ≤ _ at e
  rwa [hm, t.longestWord_eval, t.longest_inversions, ← t.longestWord_length, List.length_map] at e

end CatLib.WZW.DynkinType
