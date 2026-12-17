/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:20:19 +08:00
-/
module

public import CatLib.Modular.WZW.ReducedTransfer
public import CatLib.Modular.WZW.LongestOpposition
public import CatLib.Modular.WZW.LongestCrossing

/-! # The longest operator on simple generators

A reduced word sending a simple root to the negative of another one
factors through the corresponding positive transfer followed by the
final reflection. This gives the longest action from rank-two checks
and discharges all of these checks for the simply laced families.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open RootPairing QuantumGroup QuantumGroup.Lusztig WeightModule WeightModule.Weyl
set_option backward.isDefEq.respectTransparency false

variable (t : DynkinType) (k : ℕ)
local notation "I" => Fin t.rank
local notation "D" => t.quantumDatum k
local notation "P" => t.rootPairing ℝ

/-- The integral degree action in the basic-form realization. -/
theorem degree_word_form (l : List I) (a : I → ℤ) (j : I) :
    (Weyl.degree (D) l a j : ℝ) =
      t.levelForm.form ((t.weylEquiv (t.wordEval l)).val (t.dynkinCoordinates.symm a))
        (Pi.single j 1) := by
  induction l generalizing j with
  | nil =>
    rw [degree_nil, wordEval_nil, map_one]
    change (a j : ℝ) = t.levelForm.form (t.dynkinCoordinates.symm a) (Pi.single j 1)
    simpa only [Equiv.apply_symm_apply] using
      t.dynkinCoordinates_apply (t.dynkinCoordinates.symm a) j
  | cons i l ih =>
    let x := (t.weylEquiv (t.wordEval l)).val (t.dynkinCoordinates.symm a)
    rw [degree_cons, reflectedDegree, Int.cast_sub, Int.cast_mul, ih, ih,
      wordEval_cons, map_mul]
    change t.levelForm.form x (Pi.single j 1) -
        t.levelForm.form x (Pi.single i 1) * (t.cartan i j : ℝ) =
      t.levelForm.form ((t.weylEquiv (t.simpleWeyl i)).val x) (Pi.single j 1)
    rw [simpleWeyl, weylEquiv_reflection, coreflection_apply, simple_coroot,
      LinearMap.map_sub₂, LinearMap.map_smul₂, smul_eq_mul, levelForm_entry,
      t.levelForm.symmetric.eq x (Pi.single i 1), t.levelForm_simple]
    unfold corootScale
    ring

theorem weylEquiv_nodeImage (w : (P).weylGroup) (i : I) :
    (t.weylEquiv w).val (Pi.single i 1) = (P).coroot (t.nodeImage w i) := by
  rw [← t.simple_coroot ℝ i, weylEquiv, LieTheory.Affine.weylCoweightEquiv_val,
    RootPairing.Equiv.coweightEquiv_apply, RootPairing.Hom.coroot_coweightMap_apply]
  rfl

theorem negative_node_data {l : List I} {j i : I}
    (hr : t.nodeImage (t.wordEval l) j = (P).reflectionPerm (t.simpleIndex ℝ i) (t.simpleIndex ℝ i)) :
    (D).param j = (D).param i ∧ ∀ a, Weyl.degree (D) l a i = -a j := by
  let w := t.weylEquiv (t.wordEval l)
  have hj : w.val (Pi.single j 1) = -Pi.single i 1 := by
    unfold w
    rw [t.weylEquiv_nodeImage, hr, coroot_reflectionPerm,
      coreflection_apply_self, t.simple_coroot]
  constructor
  · have he := t.levelForm.invariant w (Pi.single j 1) (Pi.single j 1)
    rw [hj, LinearMap.map_neg₂, map_neg, neg_neg,
      t.levelForm_entry, t.levelForm_entry, t.cartan_diag, t.cartan_diag] at he
    have hs : t.corootScale i = t.corootScale j := by
      exact_mod_cast mul_right_cancel₀ (by norm_num : ((2 : ℤ) : ℝ) ≠ 0) he
    have hd : t.d j = t.d i := by
      apply Nat.eq_of_mul_eq_mul_left (t.corootScale_pos i)
      rw [t.corootScale_mul, hs, t.corootScale_mul]
    exact congrArg ((D).q ^ ·) hd
  · intro a
    have e := t.levelForm.invariant w (t.dynkinCoordinates.symm a) (Pi.single j 1)
    rw [hj, map_neg, ← t.dynkinCoordinates_apply, Equiv.apply_symm_apply] at e
    apply Int.cast_injective (α := ℝ)
    rw [t.degree_word_form, Int.cast_neg]
    rw [← e, neg_neg]

theorem opposes_of_reduced
    (h : ∀ (X : WeightModule (D)) (hX : X.HasIntegralWeights), EdgeTransfers hX)
    {l : List I} (hl : t.IsReducedWord l) {j i : I}
    (hr : t.nodeImage (t.wordEval l) j = (P).reflectionPerm (t.simpleIndex ℝ i) (t.simpleIndex ℝ i)) :
    Opposes (D) l j i := by
  obtain ⟨hq,hc⟩ := t.negative_node_data k hr
  refine ⟨hq,hc,?_⟩
  intro X hX s n x
  have hn : ¬ (t.base ℝ).IsPos (t.nodeImage (t.wordEval l) j) := by
    rw [hr]
    exact mt (Base.IsPos.neg_iff_not (t.base ℝ) _).mp
      (not_not.mpr ((t.base ℝ).isPos_of_mem_support (t.simpleIndex ℝ i).property))
  obtain ⟨u,hu,hs⟩ := t.peel l j ((t.nodeValue_sign _ _).2.mp hn)
  have hp : t.nodeImage (t.wordEval u) j = (t.simpleIndex ℝ i).val := by
    rw [hu, t.nodeImage_mul]
    change (P).weylGroupToPerm (t.wordEval l)
      ((P).reflectionPerm (t.simpleIndex ℝ j) (t.simpleIndex ℝ j)) = _
    apply (P).root.injective
    rw [← weylGroup_apply_root, root_reflectionPerm, reflection_apply_self, smul_neg,
      weylGroup_apply_root]
    change -(P).root (t.nodeImage (t.wordEval l) j) = _
    rw [hr, root_reflectionPerm, reflection_apply_self, neg_neg]
  have h₁ : t.wordEval (u ++ [j]) = t.wordEval l := by
    rw [wordEval_append, wordEval_singleton, hu, mul_assoc]
    nth_rw 1 [← t.simpleWeyl_inv j]
    rw [inv_mul_cancel, mul_one]
  have h₂ : t.wordEval (i :: u) = t.wordEval l := by
    rw [wordEval_cons, ← h₁, wordEval_append, wordEval_singleton]
    exact (t.nodeImage_conj _ hp).symm
  have hu' := (hl.replace h₁ (by simpa using hs)).prefix
  have e := word_eq_of_reduced (h X hX) hl (hl.replace h₂ hs) h₂
  rw [e]
  exact (transfers_of_reduced (h X hX) hu' hp).opposite s n x

theorem longestAction_of_edges
    (h : ∀ (X : WeightModule (D)) (hX : X.HasIntegralWeights), EdgeTransfers hX) :
    t.LongestAction k := by
  intro i
  obtain ⟨j,hj⟩ := t.longest_opposition i
  exact ⟨j,t.opposes_of_reduced k h t.longestWord_reduced hj⟩

/-- All levels of types A, D and E. -/
theorem longestAction_simply_laced (hl : t.lacing = 1) : t.LongestAction k :=
  t.longestAction_of_edges k (fun _ hX => edgeTransfers_of_simply_laced hl hX)

end CatLib.WZW.DynkinType
