/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.HopfAlgebra.Quantum.Reducibility.Words
public import CatLib.HopfAlgebra.Quantum.LatticeTriangular
public import CatLib.HopfAlgebra.Quantum.Triangular.Relations
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Module

@[expose] public section
namespace CatLib

/-
Commutation of words in the raising (or lowering) generators of a quantised enveloping algebra
with the generators.
-/

/-!
# Words in the generators of a quantised enveloping algebra and their commutators

A word `w` in the letters `I` can be evaluated at a family `a : I → A` of elements of an
algebra: `Words.eval a` takes the product in the order of the word and `Words.evalRev a` in the
reverse order.

The results are stated for families `e f : I → A` and `g : Λ → A` in an arbitrary algebra that
satisfy the relations of `U_q(𝔤)` other than the Serre relations (`Triangular.IsPreRep` for the
datum `Words.preDatum q R`); the generators of `U_q(𝔤)` are such families
(`Uq.isPreRep_generators`), and so are their images in the endomorphisms of a module.  We prove
the commutation formulas of Lusztig (*Introduction to quantum groups*, 3.1.6), in which the skew
derivations `derL i`, `derR i` of `CatLib.HopfAlgebra.Quantum.Reducibility.Words` appear.  With
`c_i = (q_i - q_i⁻¹)⁻¹` and `g_i = g (root i)`:

* `Words.eval_e_mul_f`:
  `x⁺ f_i - f_i x⁺ = c_i ((derR i x)⁺ g_i - g_i⁻¹ (derL i x)⁺)`, where `x⁺ = eval e x`;
* `Words.e_mul_evalRev_f`:
  `e_i y⁻ - y⁻ e_i = c_i (g_i (derR i y)⁻ - (derL i y)⁻ g_i⁻¹)`, where `y⁻ = evalRev f y`;
* `Words.e_mul_evalRev_fg`: the same for the letters `f_j g_j` instead of `f_j`; for `y` of
  weight `ν` it reads
  `e_i y° = q ^ (-(α_i | ν)) y° e_i + c_i (g_i ^ 2 (derR i y)° - q ^ (i · i - (α_i | ν)) (derL i y)°)`.
-/

namespace QuantumGroup

namespace Words

open Finsupp

variable {I : Type*} {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A]

/-- Evaluation of (linear combinations of) words at a family `a` of elements of an algebra:
the word `[i₁, …, iₙ]` goes to `a i₁ * ⋯ * a iₙ`. -/
noncomputable def eval (a : I → A) : (List I →₀ k) →ₗ[k] A :=
  Finsupp.linearCombination k fun w => (w.map a).prod

/-- Evaluation of (linear combinations of) words in the reverse order: the word `[i₁, …, iₙ]`
goes to `a iₙ * ⋯ * a i₁`. -/
noncomputable def evalRev (a : I → A) : (List I →₀ k) →ₗ[k] A :=
  Finsupp.linearCombination k fun w => (w.reverse.map a).prod

/-- Evaluation of a word. -/
@[simp]
theorem eval_single (a : I → A) (w : List I) (c : k) :
    eval a (single w c) = c • (w.map a).prod := by
  simp [eval]

/-- Reverse evaluation of a word. -/
@[simp]
theorem evalRev_single (a : I → A) (w : List I) (c : k) :
    evalRev a (single w c) = c • (w.reverse.map a).prod := by
  simp [evalRev]

/-- Evaluation turns left multiplication by a letter into left multiplication. -/
theorem eval_consL (a : I → A) (j : I) (x : List I →₀ k) :
    eval a (consL j x) = a j * eval a x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy, mul_add]
  | single w c => simp

/-- Evaluation turns right multiplication by a letter into right multiplication. -/
theorem eval_snocR (a : I → A) (j : I) (x : List I →₀ k) :
    eval a (snocR j x) = eval a x * a j := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy, add_mul]
  | single w c => simp

/-- Reverse evaluation turns left multiplication by a letter into right multiplication. -/
theorem evalRev_consL (a : I → A) (j : I) (x : List I →₀ k) :
    evalRev a (consL j x) = evalRev a x * a j := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy, add_mul]
  | single w c => simp

/-- Reverse evaluation turns right multiplication by a letter into left multiplication. -/
theorem evalRev_snocR (a : I → A) (j : I) (x : List I →₀ k) :
    evalRev a (snocR j x) = a j * evalRev a x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy, mul_add]
  | single w c => simp

/-- Algebra maps commute with evaluation. -/
theorem map_eval {B : Type*} [Ring B] [Algebra k B] (f : A →ₐ[k] B) (a : I → A)
    (x : List I →₀ k) : f (eval a x) = eval (fun i => f (a i)) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single w c => simp [map_list_prod, List.map_map, Function.comp_def]

/-- Algebra maps commute with reverse evaluation. -/
theorem map_evalRev {B : Type*} [Ring B] [Algebra k B] (f : A →ₐ[k] B) (a : I → A)
    (x : List I →₀ k) : f (evalRev a x) = evalRev (fun i => f (a i)) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single w c => simp [map_list_prod, List.map_map, Function.comp_def]

section PreRep

open Finsupp Triangular

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {k : Type*} [Field k]

variable {P : Datum k I} {R : LatticeDatum P Λ}
  {A : Type*} [Ring A] [Algebra k A] {e f : I → A} {g : Λ → A}

/-- The image of families satisfying the relations under an algebra map satisfies them. -/
theorem isPreRep_map {B : Type*} [Ring B] [Algebra k B] (φ : A →ₐ[k] B) {D : SkewData k I Λ}
    (h : IsPreRep D e f g) :
    IsPreRep D (fun i => φ (e i)) (fun i => φ (f i)) (fun μ => φ (g μ)) where
  g_zero := by rw [h.g_zero, map_one]
  g_add μ ν := by rw [h.g_add, map_mul]
  g_e μ i := by rw [← map_mul, h.g_e, map_smul, map_mul]
  g_f μ i := by rw [← map_mul, h.g_f, map_smul, map_mul]
  e_f i := by
    rw [← map_mul, h.e_f, map_add, map_mul, map_smul, map_sub]
  e_f_ne i j hij := by rw [← map_mul, h.e_f_ne i j hij, map_mul]

/-- The relation between `g μ` and `e i`, with the scalar spelled out. -/
theorem g_mul_e (h : IsPreRep (R.serreDatum.toSkewData) e f g) (μ : Λ) (i : I) :
    g μ * e i = ((P.q ^ R.pairing i μ : kˣ) : k) • (e i * g μ) :=
  h.g_e μ i

/-- The relation between `g μ` and `f i`, with the scalar spelled out. -/
theorem g_mul_f (h : IsPreRep (R.serreDatum.toSkewData) e f g) (μ : Λ) (i : I) :
    g μ * f i = ((P.q ^ (-R.pairing i μ) : kˣ) : k) • (f i * g μ) := by
  have h' : g μ * f i = ((P.q ^ R.pairing i (-μ) : kˣ) : k) • (f i * g μ) := h.g_f μ i
  rw [h', map_neg]

/-- The group-like elements commute with each other. -/
theorem g_mul_g_comm (h : IsPreRep (R.serreDatum.toSkewData) e f g) (μ ν : Λ) : g μ * g ν = g ν * g μ :=
  h.g_comm μ ν

/-- `g (-μ)` is a left inverse of `g μ`. -/
theorem g_neg_mul_g (h : IsPreRep (R.serreDatum.toSkewData) e f g) (μ : Λ) : g (-μ) * g μ = 1 := by
  rw [← h.g_add, neg_add_cancel, h.g_zero]

/-- `g (-μ)` is a right inverse of `g μ`. -/
theorem g_mul_g_neg (h : IsPreRep (R.serreDatum.toSkewData) e f g) (μ : Λ) : g μ * g (-μ) = 1 := by
  rw [← h.g_add, add_neg_cancel, h.g_zero]

/-- `g μ` commutes with a product of `e`s up to a power of `P.q`. -/
theorem g_mul_prod_e (h : IsPreRep (R.serreDatum.toSkewData) e f g) (μ : Λ) (w : List I) :
    g μ * (w.map e).prod =
      ((P.q ^ (w.map fun j => R.pairing j μ).sum : kˣ) : k) • ((w.map e).prod * g μ) := by
  induction w with
  | nil => simp
  | cons j w ih =>
    rw [List.map_cons, List.prod_cons, ← mul_assoc, g_mul_e h, smul_mul_assoc, mul_assoc, ih,
      mul_smul_comm, smul_smul, List.map_cons, List.sum_cons, zpow_add, Units.val_mul, mul_assoc]

/-- `g μ` commutes with a product of `f`s up to a power of `P.q`. -/
theorem g_mul_prod_f (h : IsPreRep (R.serreDatum.toSkewData) e f g) (μ : Λ) (w : List I) :
    g μ * (w.map f).prod =
      ((P.q ^ (-(w.map fun j => R.pairing j μ).sum) : kˣ) : k) • ((w.map f).prod * g μ) := by
  induction w with
  | nil => simp
  | cons j w ih =>
    rw [List.map_cons, List.prod_cons, ← mul_assoc, g_mul_f h, smul_mul_assoc, mul_assoc, ih,
      mul_smul_comm, smul_smul, List.map_cons, List.sum_cons, neg_add, zpow_add, Units.val_mul,
      mul_assoc]

/-- `g μ` commutes with a product of the elements `f j * g (root j)` up to a power of `P.q`. -/
theorem g_mul_prod_fg (h : IsPreRep (R.serreDatum.toSkewData) e f g) (μ : Λ) (w : List I) :
    g μ * (w.map fun j => f j * g (R.root j)).prod =
      ((P.q ^ (-(w.map fun j => R.pairing j μ).sum) : kˣ) : k) •
        ((w.map fun j => f j * g (R.root j)).prod * g μ) := by
  induction w with
  | nil => simp
  | cons j w ih =>
    have h1 : g μ * (f j * g (R.root j)) =
        ((P.q ^ (-R.pairing j μ) : kˣ) : k) • (f j * g (R.root j) * g μ) := by
      rw [← mul_assoc, g_mul_f h, smul_mul_assoc, mul_assoc, g_mul_g_comm h μ, mul_assoc]
    rw [List.map_cons, List.prod_cons, ← mul_assoc, h1, smul_mul_assoc, mul_assoc, ih,
      mul_smul_comm, smul_smul, List.map_cons, List.sum_cons, neg_add, zpow_add, Units.val_mul]
    simp only [mul_assoc]

/-- The sum of the pairings of the letters of a word with `root i` is `(α_i | ν)`. -/
theorem sum_pairing_root (i : I) (w : List I) :
    (w.map fun j => R.pairing j (R.root i)).sum = pair P.toCartanDatum i w := by
  simp only [pair, R.compatible]
  rfl

/-- `g_i` commutes with a word in the `e`s up to `P.q ^ (α_i | ν)`. -/
theorem g_root_mul_eval_e (h : IsPreRep (R.serreDatum.toSkewData) e f g) (i : I) (w : List I) (c : k) :
    g (R.root i) * eval e (single w c) =
      ((P.q ^ pair P.toCartanDatum i w : kˣ) : k) • (eval e (single w c) * g (R.root i)) := by
  rw [eval_single, mul_smul_comm, g_mul_prod_e h, sum_pairing_root, smul_mul_assoc, smul_comm]

/-- `g_i` commutes with a reversed word in the `f`s up to `P.q ^ (-(α_i | ν))`. -/
theorem g_root_mul_evalRev_f (h : IsPreRep (R.serreDatum.toSkewData) e f g) (i : I) (w : List I) (c : k) :
    g (R.root i) * evalRev f (single w c) =
      ((P.q ^ (-pair P.toCartanDatum i w) : kˣ) : k) • (evalRev f (single w c) * g (R.root i)) := by
  rw [evalRev_single, mul_smul_comm, g_mul_prod_f h, sum_pairing_root, smul_mul_assoc, smul_comm]
  simp [pair, List.sum_reverse]

/-- `g_i` commutes with a reversed word in the `f_j g_j` up to `P.q ^ (-(α_i | ν))`. -/
theorem g_root_mul_evalRev_fg (h : IsPreRep (R.serreDatum.toSkewData) e f g) (i : I) (w : List I) (c : k) :
    g (R.root i) * evalRev (fun j => f j * g (R.root j)) (single w c) =
      ((P.q ^ (-pair P.toCartanDatum i w) : kˣ) : k) •
        (evalRev (fun j => f j * g (R.root j)) (single w c) * g (R.root i)) := by
  rw [evalRev_single, mul_smul_comm, g_mul_prod_fg h, sum_pairing_root, smul_mul_assoc,
    smul_comm]
  simp [pair, List.sum_reverse]

/-- `g_i⁻¹ f_j = P.q ^ (i · j) f_j g_i⁻¹`. -/
theorem g_neg_root_mul_f (h : IsPreRep (R.serreDatum.toSkewData) e f g) (i j : I) :
    g (-R.root i) * f j = ((P.q ^ P.pairing i j : kˣ) : k) • (f j * g (-R.root i)) := by
  rw [g_mul_f h]
  simp [R.compatible, CartanDatum.pairing]

/-- `e_j g_i⁻¹ = P.q ^ (i · j) g_i⁻¹ e_j`. -/
theorem e_mul_g_neg_root (h : IsPreRep (R.serreDatum.toSkewData) e f g) (i j : I) :
    e j * g (-R.root i) = ((P.q ^ P.pairing i j : kˣ) : k) • (g (-R.root i) * e j) := by
  have hz : P.pairing i j + R.pairing j (-R.root i) = 0 := by
    rw [map_neg, R.compatible]
    exact add_neg_cancel _
  rw [g_mul_e h, smul_smul, ← Units.val_mul, ← zpow_add, hz, zpow_zero, Units.val_one, one_smul]

/-- `e_i g_j = P.q ^ (-(i · j)) g_j e_i`. -/
theorem e_mul_g_root (h : IsPreRep (R.serreDatum.toSkewData) e f g) (i j : I) :
    e i * g (R.root j) = ((P.q ^ (-P.pairing i j) : kˣ) : k) • (g (R.root j) * e i) := by
  have hz : -P.pairing i j + R.pairing i (R.root j) = 0 := by
    rw [R.compatible, pairing_comm P.toCartanDatum i j]
    exact neg_add_cancel _
  rw [g_mul_e h, smul_smul, ← Units.val_mul, ← zpow_add, hz, zpow_zero, Units.val_one, one_smul]

/-- `g μ` commutes with the evaluation at the `e`s of an element of weight `ν` up to a power of
`P.q`. -/
theorem g_mul_eval_e_of_mem_wt (h : IsPreRep (R.serreDatum.toSkewData) e f g) (μ : Λ) {ν : Multiset I}
    {x : List I →₀ k} (hx : x ∈ wt k ν) :
    g μ * eval e x =
      ((P.q ^ (ν.map fun j => R.pairing j μ).sum : kˣ) : k) • (eval e x * g μ) := by
  unfold wt at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    obtain rfl : (w : Multiset I) = ν := hw
    rw [eval_single, one_smul, g_mul_prod_e h, Multiset.map_coe, Multiset.sum_coe]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, mul_add, hx, hy, add_mul, smul_add]
  | smul c x _ hx => rw [map_smul, mul_smul_comm, hx, smul_mul_assoc, smul_comm]

/-- `g μ` commutes with the reverse evaluation at the `f_j g_j` of an element of weight `ν` up
to a power of `P.q`. -/
theorem g_mul_evalRev_fg_of_mem_wt (h : IsPreRep (R.serreDatum.toSkewData) e f g) (μ : Λ) {ν : Multiset I}
    {x : List I →₀ k} (hx : x ∈ wt k ν) :
    g μ * evalRev (fun j => f j * g (R.root j)) x =
      ((P.q ^ (-(ν.map fun j => R.pairing j μ).sum) : kˣ) : k) •
        (evalRev (fun j => f j * g (R.root j)) x * g μ) := by
  unfold wt at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    obtain rfl : (w : Multiset I) = ν := hw
    rw [evalRev_single, one_smul, g_mul_prod_fg h, Multiset.map_coe, Multiset.sum_coe,
      List.map_reverse, List.sum_reverse]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, mul_add, hx, hy, add_mul, smul_add]
  | smul c x _ hx => rw [map_smul, mul_smul_comm, hx, smul_mul_assoc, smul_comm]

/-- The pairing of a multiset of letters with `root i` is `(α_i | ν)`. -/
theorem sum_pairing_root_multiset (i : I) (ν : Multiset I) :
    (ν.map fun j => R.pairing j (R.root i)).sum = pairM P.toCartanDatum i ν := by
  simp only [pairM, R.compatible]
  rfl

/-- `g_i` commutes with the evaluation at the `e`s of an element of weight `ν` up to
`P.q ^ (α_i | ν)`. -/
theorem g_root_mul_eval_e_of_mem_wt (h : IsPreRep (R.serreDatum.toSkewData) e f g) (i : I)
    {ν : Multiset I} {x : List I →₀ k} (hx : x ∈ wt k ν) :
    g (R.root i) * eval e x = ((P.q ^ pairM P.toCartanDatum i ν : kˣ) : k) • (eval e x * g (R.root i)) := by
  rw [g_mul_eval_e_of_mem_wt h _ hx, sum_pairing_root_multiset]

/-- `g_i` commutes with the reverse evaluation at the `f_j g_j` of an element of weight `ν` up to
`P.q ^ (-(α_i | ν))`. -/
theorem g_root_mul_evalRev_fg_of_mem_wt (h : IsPreRep (R.serreDatum.toSkewData) e f g) (i : I)
    {ν : Multiset I} {x : List I →₀ k} (hx : x ∈ wt k ν) :
    g (R.root i) * evalRev (fun j => f j * g (R.root j)) x =
      ((P.q ^ (-pairM P.toCartanDatum i ν) : kˣ) : k) •
        (evalRev (fun j => f j * g (R.root j)) x * g (R.root i)) := by
  rw [g_mul_evalRev_fg_of_mem_wt h _ hx, sum_pairing_root_multiset]

variable [DecidableEq I]

/-- The commutator of `e_i` and `f_j` for arbitrary `i`, `j`. -/
theorem e_mul_f_sub_ite (h : IsPreRep (R.serreDatum.toSkewData) e f g) (i j : I) :
    e i * f j - f j * e i =
      if j = i then cst P.q P.toCartanDatum i • (g (R.root i) - g (-R.root i)) else 0 := by
  split_ifs with hji
  · subst hji
    rw [h.e_f j, add_sub_cancel_left]
    rfl
  · rw [h.e_f_ne i j (fun hij => hji hij.symm), sub_self]

/-- Commutation of `e_i` with a reversed word in the `f`s (Lusztig 3.1.6):
`e_i y⁻ - y⁻ e_i = c_i (g_i (derR i y)⁻ - (derL i y)⁻ g_i⁻¹)`. -/
theorem e_mul_evalRev_f (h : IsPreRep (R.serreDatum.toSkewData) e f g) (i : I) (y : List I →₀ k) :
    e i * evalRev f y - evalRev f y * e i =
      cst P.q P.toCartanDatum i • (g (R.root i) * evalRev f (derR P.q P.toCartanDatum i y) -
        evalRev f (derL P.q P.toCartanDatum i y) * g (-R.root i)) := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, mul_add, add_mul, smul_add, smul_sub] at hx hy ⊢
    rw [add_sub_add_comm, hx, hy]
    abel
  | single w c =>
    induction w generalizing c with
    | nil => simp [derLWord, derRWord]
    | cons j w ih =>
      have e1 : ∀ Y : A, e i * (Y * f j) - Y * f j * e i =
          (e i * Y - Y * e i) * f j + Y * (e i * f j - f j * e i) := fun Y => by noncomm_ring
      rw [← consL_single, evalRev_consL, e1, ih, e_mul_f_sub_ite h, derR_consL, derL_consL]
      simp only [map_add, map_smul, evalRev_consL]
      split_ifs with hji
      · subst hji
        have hb := g_root_mul_evalRev_f h j w c
        have hu : ((P.q ^ pair P.toCartanDatum j w : kˣ) : k) * ((P.q ^ (-pair P.toCartanDatum j w) : kˣ) : k) = 1 := by
          rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
        simp only [twist_single, map_smul, mul_add, add_mul, sub_mul, mul_sub, smul_mul_assoc,
          mul_smul_comm, mul_assoc, g_neg_root_mul_f h, smul_sub, smul_add, hb, smul_smul, hu,
          one_smul]
        abel
      · simp only [map_zero, zero_add, mul_zero, sub_mul, smul_mul_assoc, mul_smul_comm,
          mul_assoc, g_neg_root_mul_f h, smul_sub, add_zero]

/-- Commutation of a word in the `e`s with `f_i` (Lusztig 3.1.6):
`x⁺ f_i - f_i x⁺ = c_i ((derR i x)⁺ g_i - g_i⁻¹ (derL i x)⁺)`. -/
theorem eval_e_mul_f (h : IsPreRep (R.serreDatum.toSkewData) e f g) (i : I) (x : List I →₀ k) :
    eval e x * f i - f i * eval e x =
      cst P.q P.toCartanDatum i • (eval e (derR P.q P.toCartanDatum i x) * g (R.root i) -
        g (-R.root i) * eval e (derL P.q P.toCartanDatum i x)) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, mul_add, add_mul, smul_add, smul_sub] at hx hy ⊢
    rw [add_sub_add_comm, hx, hy]
    abel
  | single w c =>
    induction w generalizing c with
    | nil => simp [derLWord, derRWord]
    | cons j w ih =>
      have e1 : ∀ X : A, e j * X * f i - f i * (e j * X) =
          e j * (X * f i - f i * X) + (e j * f i - f i * e j) * X := fun X => by noncomm_ring
      rw [← consL_single, eval_consL, e1, ih, derR_consL, derL_consL, e_mul_f_sub_ite h]
      by_cases hji : j = i
      · subst hji
        have hb := g_root_mul_eval_e h j w c
        rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]
        simp only [twist_single, map_add, map_smul, eval_consL, mul_add, add_mul, sub_mul,
          mul_sub, smul_mul_assoc, mul_smul_comm, ← mul_assoc, e_mul_g_neg_root h, smul_sub,
          smul_add, hb, smul_smul]
        abel
      · rw [ite_eq_right (fun hij => hji hij.symm), ite_eq_right hji, ite_eq_right hji]
        simp only [map_smul, eval_consL, zero_add, zero_mul, mul_sub,
          smul_mul_assoc, mul_smul_comm, ← mul_assoc, e_mul_g_neg_root h, smul_sub, add_zero]

/-- The twisted commutator of `e_i` with `f_j g_j`. -/
theorem e_mul_fg (h : IsPreRep (R.serreDatum.toSkewData) e f g) (i j : I) :
    e i * (f j * g (R.root j)) =
      ((P.q ^ (-P.pairing i j) : kˣ) : k) • (f j * g (R.root j) * e i) +
        if j = i then cst P.q P.toCartanDatum i • (g (R.root i) * g (R.root i) - 1) else 0 := by
  have h1 : e i * (f j * g (R.root j)) =
      f j * (e i * g (R.root j)) + (e i * f j - f j * e i) * g (R.root j) := by noncomm_ring
  rw [h1, e_mul_g_root h, e_mul_f_sub_ite h, mul_smul_comm, mul_assoc]
  split_ifs with hji
  · subst hji
    rw [smul_mul_assoc, sub_mul, g_neg_mul_g h]
  · rw [zero_mul]

/-- Commutation of `e_i` with a reversed word in the elements `f_j g_j`: for a word `w` of weight
`ν` and `y° = evalRev (f g) w`,
`e_i y° = P.q ^ (-(α_i | ν)) y° e_i + c_i (g_i ^ 2 (derR i y)° - P.q ^ (i · i - (α_i | ν)) (derL i y)°)`. -/
theorem e_mul_evalRev_fg (h : IsPreRep (R.serreDatum.toSkewData) e f g) (i : I) (w : List I) (c : k) :
    e i * evalRev (fun j => f j * g (R.root j)) (single w c) =
      ((P.q ^ (-pair P.toCartanDatum i w) : kˣ) : k) •
          (evalRev (fun j => f j * g (R.root j)) (single w c) * e i) +
        cst P.q P.toCartanDatum i • (g (R.root i) * g (R.root i) *
            evalRev (fun j => f j * g (R.root j)) (derR P.q P.toCartanDatum i (single w c)) -
          ((P.q ^ (P.pairing i i - pair P.toCartanDatum i w) : kˣ) : k) •
            evalRev (fun j => f j * g (R.root j)) (derL P.q P.toCartanDatum i (single w c))) := by
  induction w generalizing c with
  | nil => simp [derLWord, derRWord]
  | cons j w ih =>
    have hb := g_root_mul_evalRev_fg h i w c
    have hg2 : g (R.root i) * g (R.root i) * evalRev (fun j => f j * g (R.root j)) (single w c) =
        ((P.q ^ (-pair P.toCartanDatum i w + -pair P.toCartanDatum i w) : kˣ) : k) •
          (evalRev (fun j => f j * g (R.root j)) (single w c) * (g (R.root i) * g (R.root i))) := by
      rw [mul_assoc, hb, mul_smul_comm, ← mul_assoc, hb, smul_mul_assoc, smul_smul, mul_assoc,
        ← Units.val_mul, ← zpow_add]
    rw [← consL_single, evalRev_consL, ← mul_assoc, ih, derR_consL, derL_consL]
    simp only [map_add, map_smul, evalRev_consL, add_mul, smul_mul_assoc, mul_assoc, sub_mul,
      e_mul_fg h i j, mul_add, mul_smul_comm, smul_add, smul_sub, smul_smul, pair_cons]
    split_ifs with hji
    · subst hji
      simp only [twist_single, map_smul, mul_smul_comm, ← mul_assoc, hg2, smul_smul, mul_one,
        smul_sub, mul_sub]
      have e1 : ((P.q ^ (-pair P.toCartanDatum j w) : kˣ) : k) * ((P.q ^ (-P.pairing j j) : kˣ) : k) =
          ((P.q ^ (-(P.pairing j j + pair P.toCartanDatum j w)) : kˣ) : k) := by
        rw [← Units.val_mul, ← zpow_add]
        congr 2
        ring
      have e2 : cst P.q P.toCartanDatum j * ((P.q ^ pair P.toCartanDatum j w : kˣ) : k) *
          ((P.q ^ (-pair P.toCartanDatum j w + -pair P.toCartanDatum j w) : kˣ) : k) =
          ((P.q ^ (-pair P.toCartanDatum j w) : kˣ) : k) * cst P.q P.toCartanDatum j := by
        rw [mul_assoc, ← Units.val_mul, ← zpow_add, mul_comm]
        congr 3
        ring
      have e3 : ((P.q ^ (P.pairing j j - (P.pairing j j + pair P.toCartanDatum j w)) : kˣ) : k) =
          ((P.q ^ (-pair P.toCartanDatum j w) : kˣ) : k) := by
        congr 2
        ring
      have e4 : ((P.q ^ (P.pairing j j - pair P.toCartanDatum j w) : kˣ) : k) =
          ((P.q ^ (-pair P.toCartanDatum j w) : kˣ) : k) * ((P.q ^ P.pairing j j : kˣ) : k) := by
        rw [← Units.val_mul, ← zpow_add]
        congr 2
        ring
      rw [e1, e2, e3, e4]
      module
    · have e1 : ((P.q ^ (-pair P.toCartanDatum i w) : kˣ) : k) * ((P.q ^ (-P.pairing i j) : kˣ) : k) =
          ((P.q ^ (-(P.pairing i j + pair P.toCartanDatum i w)) : kˣ) : k) := by
        rw [← Units.val_mul, ← zpow_add]
        congr 2
        ring
      have e4 : cst P.q P.toCartanDatum i * ((P.q ^ (P.pairing i i - pair P.toCartanDatum i w) : kˣ) : k) =
          cst P.q P.toCartanDatum i * (((P.q ^ (P.pairing i i - (P.pairing i j + pair P.toCartanDatum i w)) : kˣ) : k) *
            ((P.q ^ P.pairing i j : kˣ) : k)) := by
        rw [← Units.val_mul, ← zpow_add]
        congr 3
        ring
      simp only [map_zero, mul_zero, add_zero, zero_add, smul_zero, e1, e4]

/-- Commutation of `e_i` with the reverse evaluation at the `f_j g_j` of an element `y` of
weight `ν`:
`e_i y° = P.q ^ (-(α_i | ν)) y° e_i + c_i (g_i ^ 2 (derR i y)° - P.q ^ (i · i - (α_i | ν)) (derL i y)°)`. -/
theorem e_mul_evalRev_fg_of_mem_wt (h : IsPreRep (R.serreDatum.toSkewData) e f g) (i : I)
    {ν : Multiset I} {x : List I →₀ k} (hx : x ∈ wt k ν) :
    e i * evalRev (fun j => f j * g (R.root j)) x =
      ((P.q ^ (-pairM P.toCartanDatum i ν) : kˣ) : k) • (evalRev (fun j => f j * g (R.root j)) x * e i) +
        cst P.q P.toCartanDatum i • (g (R.root i) * g (R.root i) *
            evalRev (fun j => f j * g (R.root j)) (derR P.q P.toCartanDatum i x) -
          ((P.q ^ (P.pairing i i - pairM P.toCartanDatum i ν) : kˣ) : k) •
            evalRev (fun j => f j * g (R.root j)) (derL P.q P.toCartanDatum i x)) := by
  unfold wt at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    obtain rfl : (w : Multiset I) = ν := hw
    rw [e_mul_evalRev_fg h, pair_eq_pairM]
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [map_add, mul_add, add_mul, hx, hy]
    module
  | smul c x _ hx =>
    simp only [map_smul, mul_smul_comm, smul_mul_assoc, hx]
    module

end PreRep

end Words

end QuantumGroup
