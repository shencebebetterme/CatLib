/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 17:08:17 +08:00
-/
module

public import CatLib.LieTheory.EnvelopingAlgebra.Filtration
public import CatLib.LieTheory.EnvelopingAlgebra.IndependentWords
public import CatLib.LieTheory.EnvelopingAlgebra.SpanningWords
import Mathlib.Data.List.Count
import Mathlib.Data.List.Sort
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Fin

/-! # The filtered Poincaré–Birkhoff–Witt basis

The insertion representation uses weakly increasing lists. Kirillov
5.11 uses exponent vectors on an ordered finite basis. Replacing each
exponent by a block of repeated indices gives exactly the same product
and turns the degree bound into a word-length bound.
-/

@[expose] public section
namespace CatLib.LieTheory

open UniversalEnvelopingAlgebra UniversalEnvelopingAlgebra.Ordered
attribute [local instance 100] LieRing.ofAssociativeRing

namespace PBW

/-- Expand the exponents in order, starting at the least basis index. -/
def indices : {n : ℕ} → (Fin n → ℕ) → List (Fin n)
  | 0, _ => []
  | n + 1, a => List.replicate (a 0) 0 ++
      (indices (fun i : Fin n => a i.succ)).map Fin.succ

variable {n : ℕ}

/-- Expansion always produces a nondecreasing list. -/
theorem indices_sorted (a : Fin n → ℕ) : (indices a).Pairwise (· ≤ ·) := by
  induction n with
  | zero => simp [indices]
  | succ n ih =>
    rw [indices, List.pairwise_append]
    refine ⟨by simp, ?_, ?_⟩
    · simpa only [List.pairwise_map, Fin.succ_le_succ_iff] using
        ih (fun i => a i.succ)
    · intro i hi j _
      have e := (List.mem_replicate.mp hi).2
      subst i
      exact Fin.zero_le j

/-- Total degree is word length. -/
theorem length_indices (a : Fin n → ℕ) : (indices a).length = ∑ i, a i := by
  induction n with
  | zero => simp [indices]
  | succ n ih =>
    rw [indices, List.length_append, List.length_replicate, List.length_map,
      ih, Fin.sum_univ_succ]

/-- The multiplicity of every letter recovers its exponent. -/
theorem count_indices (a : Fin n → ℕ) (i : Fin n) : (indices a).count i = a i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [indices, List.count_append]
    cases i using Fin.cases with
    | zero =>
      rw [List.count_replicate_self, List.count_eq_zero.mpr (by simp), add_zero]
    | succ i =>
      rw [List.count_map_of_injective _ _ (Fin.succ_injective n), ih]
      simp [List.count_replicate, Ne.symm (Fin.succ_ne_zero i)]

/-- Sorting is unique, so there are no extra basis vectors indexed by
ordered words beyond the ones coming from exponent vectors. -/
theorem indices_count (w : Word (Fin n)) : indices (fun i => w.val.count i) = w.val := by
  have h : List.Perm (indices (fun i => w.val.count i)) w.val :=
    List.perm_iff_count.mpr (count_indices _)
  exact h.eq_of_pairwise' (indices_sorted _) w.property

/-- The reindexing between Kirillov's two descriptions of the PBW basis
also respects each finite filtration level. -/
def indexEquiv (n p : ℕ) :
    {a : Fin n → ℕ // ∑ i, a i ≤ p} ≃ {w : Word (Fin n) // w.val.length ≤ p} where
  toFun a := ⟨⟨indices a.val, indices_sorted _⟩, by
    simpa only [length_indices] using a.property⟩
  invFun w := ⟨fun i => w.val.val.count i, by
    rw [← length_indices, indices_count]
    exact w.property⟩
  left_inv a := Subtype.ext (funext (count_indices _))
  right_inv w := Subtype.ext (Subtype.ext (indices_count _))

/-- Evaluation of a sorted word multiplies exactly the prescribed
powers, in order, even in a noncommutative target. -/
theorem prod_indices {A : Type*} [Monoid A] (a : Fin n → ℕ) (f : Fin n → A) :
    ((indices a).map f).prod = (List.ofFn fun i => f i ^ a i).prod := by
  induction n with
  | zero => simp [indices]
  | succ n ih =>
    rw [indices, List.map_append, List.map_replicate, List.prod_append,
      List.prod_replicate, List.map_map, ih, List.ofFn_succ, List.prod_cons]
    rfl

end PBW

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] {n : ℕ}
  (b : Module.Basis (Fin n) K L)

/-- The exponent-vector monomials are linearly independent, without
restricting to a fixed degree. -/
theorem envelopingMonomial_linearIndependent :
    LinearIndependent K (envelopingMonomial K L b) := by
  let e : (Fin n → ℕ) → Word (Fin n) := fun a => ⟨PBW.indices a, PBW.indices_sorted a⟩
  have he : Function.Injective e := by
    intro a c h
    funext i
    have hc := congrArg (fun w : Word (Fin n) => w.val.count i) h
    simpa only [e, PBW.count_indices] using hc
  have h := (orderedWords_linearIndependent b).comp e he
  simpa only [Function.comp_def, e, PBW.prod_indices] using! h

/-- Kirillov 5.11. Ordered monomials of total degree at most p give a
basis of the p-th filtered piece, in arbitrary characteristic. -/
theorem filteredPBW (p : ℕ) : FilteredPBW K L b p := by
  refine ⟨(envelopingMonomial_linearIndependent b).comp _ Subtype.val_injective, ?_⟩
  let v := fun w : {w : Word (Fin n) // w.val.length ≤ p} =>
    (w.val.val.map (fun i => ι K (b i))).prod
  have e : (fun a : {a : Fin n → ℕ // ∑ i, a i ≤ p} => envelopingMonomial K L b a.val)
      = v ∘ PBW.indexEquiv n p := by
    funext a
    exact (PBW.prod_indices a.val (fun i => ι K (b i))).symm
  rw [e, (PBW.indexEquiv n p).surjective.range_comp]
  exact orderedWords_span b p

open scoped Pointwise in
/-- Every product of generators lies in the piece indexed by its length. -/
theorem envelopingWord_mem (xs : List L) :
    (xs.map (ι K)).prod ∈ envelopingFiltration K L xs.length := by
  induction xs with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.length_nil, envelopingFiltration, pow_zero]
    exact Submodule.one_le.mp le_rfl
  | cons x xs ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, Nat.add_comm]
    apply mul_mem_envelopingFiltration K L _ ih
    rw [envelopingFiltration, pow_one]
    exact le_sup_right (b := (ι K (L := L)).toLinearMap.range) ⟨x, rfl⟩

/-- The PBW basis of the entire enveloping algebra, including the empty
word. Each element is a finite linear combination of its vectors. -/
noncomputable def envelopingBasis :
    Module.Basis (Fin n → ℕ) K (UniversalEnvelopingAlgebra K L) :=
  Module.Basis.mk (envelopingMonomial_linearIndependent b) (by
    rw [← span_word_eq_top K L]
    apply Submodule.span_le.mpr
    rintro _ ⟨xs, rfl⟩
    have h := envelopingWord_mem (K := K) xs
    rw [← (filteredPBW b xs.length).2] at h
    exact Submodule.span_mono (Set.range_comp_subset_range Subtype.val
      (envelopingMonomial K L b)) h)

@[simp] theorem envelopingBasis_apply (a : Fin n → ℕ) :
    envelopingBasis b a = envelopingMonomial K L b a := Module.Basis.mk_apply _ _ _

end CatLib.LieTheory
