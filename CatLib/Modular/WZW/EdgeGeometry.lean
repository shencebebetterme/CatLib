/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:13:50 +08:00
-/
module

public import CatLib.Modular.WZW.ReducedWord
public import CatLib.Modular.WZW.QuantumDimensions
public import CatLib.HopfAlgebra.Quantum.EdgeWord

/-! # Rank-two geometry for reduced words

For a finite Dynkin diagram we verify the six ordered possibilities for
a pair of simple roots. A rank-two braid can be removed on the right
whenever both simple roots are sent to negative roots.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open RootPairing QuantumGroup LieTheory LieTheory.WeylWord
set_option backward.isDefEq.respectTransparency false
variable (t : DynkinType)
local notation "I" => Fin t.rank
local notation "P" => t.rootPairing ℝ
local notation "W" => RootPairing.weylGroup (P)

/-- Simple reflection in the original node numbering. -/
abbrev simpleWeyl (i : I) : W := weylGroup.ofIdx (P) (t.simpleIndex ℝ i)

@[simp] theorem wordEval_singleton (i : I) : t.wordEval [i] = t.simpleWeyl i := by
  rw [wordEval_cons, wordEval_nil, mul_one]

@[simp] theorem simpleWeyl_inv (i : I) : (t.simpleWeyl i)⁻¹ = t.simpleWeyl i :=
  Subtype.ext (RootPairing.Equiv.reflection_inv _ _)

/-- The Weyl image of a simple root. -/
def nodeImage (w : W) (i : I) := (P).weylGroupToPerm w (t.simpleIndex ℝ i)

@[simp] theorem nodeImage_one (i : I) : t.nodeImage 1 i = (t.simpleIndex ℝ i).val := by
  simp [nodeImage]

theorem nodeImage_mul (w v : W) (i : I) :
    t.nodeImage (w*v) i = (P).weylGroupToPerm w (t.nodeImage v i) := by
  rw [nodeImage, map_mul, Equiv.Perm.mul_apply]; rfl

theorem nodeImage_conj (w : W) {i j : I} (h : t.nodeImage w i = (t.simpleIndex ℝ j).val) :
    w * t.simpleWeyl i = t.simpleWeyl j * w := by
  apply Subtype.ext
  apply RootPairing.Equiv.weightHom_injective
  apply LinearEquiv.ext
  intro x
  change w.val.weightEquiv ((P).reflection (t.simpleIndex ℝ i) x) =
    (P).reflection (t.simpleIndex ℝ j) (w.val.weightEquiv x)
  rw [w.val.weightEquiv_reflection, ← h]
  rfl

/-- Evaluate a linear functional on the image of a simple root. -/
def nodeValue (f : Module.Dual ℝ (Fin t.rank → ℝ)) (w : W) (i : I) : ℝ :=
  f ((P).root (t.nodeImage w i))

theorem nodeValue_step (f : Module.Dual ℝ (Fin t.rank → ℝ)) (w : W) (i j : I) :
    t.nodeValue f (w * t.simpleWeyl i) j =
      t.nodeValue f w j - (t.cartan j i : ℝ) * t.nodeValue f w i := by
  simp only [nodeValue, nodeImage, ← weylGroup_apply_root, mul_smul, simpleWeyl,
    weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul, reflection_apply_root,
    t.simple_pairing_real, smul_sub, smul_comm w (_ : ℝ), map_sub, map_smul, smul_eq_mul]

/-- Functional detecting the chosen positive system. -/
def rootTest : Module.Dual ℝ (Fin t.rank → ℝ) := (P).toLinearMap.flip t.weylVector

theorem nodeValue_sign (w : W) (i : I) :
    ((t.base ℝ).IsPos (t.nodeImage w i) ↔ 0 < t.nodeValue t.rootTest w i) ∧
    (¬ (t.base ℝ).IsPos (t.nodeImage w i) ↔ t.nodeValue t.rootTest w i < 0) := by
  have pos (r) (h : (t.base ℝ).IsPos r) : 0 < t.rootTest ((P).root r) := by
    have e := ((Weight.vacuum t 0).rootValue_mem ⟨r,h⟩).1
    rw [Weight.rootValue, Weight.shifted_vacuum] at e
    exact e
  let r := t.nodeImage w i
  by_cases h : (t.base ℝ).IsPos r
  · exact ⟨iff_of_true h (pos r h), iff_of_false (not_not.mpr h) (pos r h).not_gt⟩
  · have e := pos _ ((Base.IsPos.neg_iff_not (t.base ℝ) r).mpr h)
    rw [root_neg_index, map_neg, neg_pos] at e
    exact ⟨iff_of_false h e.not_gt, iff_of_true h e⟩

/-- The six possible ordered pairs of Cartan entries at distinct nodes. -/
theorem edge_cases {i j : I} (hij : i ≠ j) :
    (t.cartan i j = 0 ∧ t.cartan j i = 0) ∨ (t.cartan i j = -1 ∧ t.cartan j i = -1) ∨
    (t.cartan i j = -1 ∧ t.cartan j i = -2) ∨ (t.cartan i j = -2 ∧ t.cartan j i = -1) ∨
    (t.cartan i j = -1 ∧ t.cartan j i = -3) ∨ (t.cartan i j = -3 ∧ t.cartan j i = -1) := by
  have h₁ : (P).root (t.simpleIndex ℝ i) ≠ (P).root (t.simpleIndex ℝ j) :=
    fun e => hij ((t.simpleIndex ℝ).injective (Subtype.ext ((P).root.injective e)))
  have h₂ : (P).root (t.simpleIndex ℝ i) ≠ -(P).root (t.simpleIndex ℝ j) := by
    intro h
    rw [simple_root, simple_root] at h
    have e := congrFun h i
    simp [hij] at e
  have h := (P).pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed'
    (t.simpleIndex ℝ i) (t.simpleIndex ℝ j) h₁ h₂
  simp only [t.pairing_simple, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
  have := t.cartan_nonpos i j hij
  omega

variable (k : ℕ)
local notation "D" => t.quantumDatum k

theorem edge_bound {i j : I} (hij : i ≠ j) : (D).A i j * (D).A j i ≤ 3 := by
  change t.cartan j i * t.cartan i j ≤ 3
  rcases t.edge_cases hij with h|h|h|h|h|h <;> rw [h.1,h.2] <;> decide

private theorem nodeValue_word (f : Module.Dual ℝ (Fin t.rank → ℝ)) (w : W)
    (i : I) (l : List I) (j : I) :
    t.nodeValue f (w * t.wordEval (i::l)) j =
      t.nodeValue f (w * t.simpleWeyl i * t.wordEval l) j := by
  rw [wordEval_cons, ← mul_assoc]

private theorem nodeValue_shortWord (f : Module.Dual ℝ (Fin t.rank → ℝ)) (w : W)
    {i j : I} (hij : i ≠ j) :
    t.nodeValue f (w * t.wordEval ((D).shortWord i j)) i =
      t.nodeValue f w ((D).edgeOpposite i j) := by
  unfold Datum.shortWord Datum.edgeOpposite
  have he (i j : I) : (D).A i j = t.cartan j i := rfl
  rcases t.edge_cases hij with h|h|h|h|h|h <;>
    norm_num [he,h.1,h.2]
  all_goals
    simp only [nodeValue_word, wordEval_nil, mul_one, nodeValue_step, h.1, h.2, cartan_diag]
    ring

theorem nodeImage_shortWord {i j : I} (hij : i ≠ j) :
    t.nodeImage (t.wordEval ((D).shortWord i j)) i =
      (t.simpleIndex ℝ ((D).edgeOpposite i j)).val := by
  apply (P).root.injective
  funext b
  have he := t.nodeValue_shortWord k (LinearMap.proj b) 1 hij
  rw [one_mul, nodeValue, nodeValue, nodeImage_one] at he
  exact he

theorem wordEval_braidWord {i j : I} (hij : i ≠ j) :
    t.wordEval ((D).braidWord i j) = t.wordEval ((D).braidWord j i) := by
  rw [(D).braidWord_swap i j, wordEval_cons, Datum.braidWord, wordEval_append, wordEval_singleton]
  exact t.nodeImage_conj _ (t.nodeImage_shortWord k hij)

/-- In each step of a sequence of right multiplications the selected root is negative. -/
def descents : W → List I → Prop
  | _, [] => True
  | w, i::l => t.nodeValue t.rootTest w i < 0 ∧ descents (w * t.simpleWeyl i) l

theorem descents_braidWord (w : W) {i j : I} (hij : i ≠ j)
    (hi : t.nodeValue t.rootTest w i < 0) (hj : t.nodeValue t.rootTest w j < 0) :
    t.descents w ((D).braidWord i j).reverse := by
  have he (i j : I) : (D).A i j = t.cartan j i := rfl
  unfold Datum.braidWord Datum.shortWord
  rcases t.edge_cases hij with h|h|h|h|h|h <;>
    norm_num [he,h.1,h.2]
  all_goals
    simp only [descents, nodeValue_step, h.1, h.2, cartan_diag, Int.cast_neg, Int.cast_one,
      Int.cast_ofNat, Int.cast_zero]
    repeat' constructor
    all_goals linarith

end CatLib.WZW.DynkinType
