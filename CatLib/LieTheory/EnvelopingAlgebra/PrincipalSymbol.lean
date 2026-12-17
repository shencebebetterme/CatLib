/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 18:55:06 +08:00
-/
module

public import CatLib.LieTheory.EnvelopingAlgebra.FilteredPBW
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Principal symbols in the enveloping algebra

We use the degreewise description of the associated graded algebra. The
symbol of degree p has kernel the preceding filtration piece on F p, has
image the homogeneous piece of degree p in Sym L, and respects products.
-/

@[expose] public section
noncomputable section
namespace CatLib.LieTheory.PBW

open Module UniversalEnvelopingAlgebra
open scoped Pointwise
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] {n : ℕ}
  (b : Basis (Fin n) K L)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "F" => envelopingFiltration K L
local notation "m" => envelopingMonomial K L b

/-- The usual monomial basis in symmetric coordinates, with finite vectors
of exponents as indices. -/
def symBasis : Basis (Fin n → ℕ) K (SymmetricAlgebra K L) :=
  b.symmetricAlgebra.reindex Finsupp.equivFunOnFinite

private theorem symBasis_eq (a : Fin n → ℕ) :
    symBasis b a = (SymmetricAlgebra.equivMvPolynomial b).symm
      (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm a) 1) := by
  rw [symBasis, Basis.reindex_apply, Basis.symmetricAlgebra, Basis.map_apply]
  rfl

/-- Multiplying symmetric monomials adds their exponents. -/
theorem symBasis_mul (a c : Fin n → ℕ) :
    symBasis b a * symBasis b c = symBasis b (a + c) := by
  rw [symBasis_eq, symBasis_eq, symBasis_eq, ← map_mul, MvPolynomial.monomial_mul_monomial, one_mul]
  have h : Finsupp.equivFunOnFinite.symm (a+c) =
      Finsupp.equivFunOnFinite.symm a + Finsupp.equivFunOnFinite.symm c := by
    ext; simp
  rw [h]

/-- Extract the degree-`p` PBW coefficients as a symmetric tensor. -/
def symbol (p : ℕ) : U →ₗ[K] SymmetricAlgebra K L :=
  (envelopingBasis b).constr K fun a =>
    if ∑ i, a i = p then symBasis b a else 0

@[simp] theorem symbol_monomial (p : ℕ) (a : Fin n → ℕ) :
    symbol b p (m a) = if ∑ i, a i = p then symBasis b a else 0 := by
  rw [← envelopingBasis_apply, symbol, Basis.constr_basis]

/-- The piece strictly below `p`, including the zero piece below degree zero. -/
def lower (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] :
    ℕ → Submodule K (UniversalEnvelopingAlgebra K L)
  | 0 => ⊥
  | p+1 => envelopingFiltration K L p

/-- The degree-`p` symbol kills all lower filtration pieces. -/
theorem symbol_lower {p : ℕ} {x : U} (hx : x ∈ lower K L p) : symbol b p x = 0 := by
  cases p with
  | zero => rw [show x = 0 from hx, map_zero]
  | succ p =>
    rw [lower, ← (filteredPBW b p).2] at hx
    induction hx using Submodule.span_induction with
    | mem _ ha =>
      obtain ⟨⟨a,ha⟩,rfl⟩ := ha
      rw [symbol_monomial, ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_of_le ha))]
    | zero => exact map_zero _
    | add a c _ _ ha hc => rw [map_add, ha, hc, add_zero]
    | smul k a _ ha => rw [map_smul, ha, smul_zero]

private theorem mono_mem {p : ℕ} (a : Fin n → ℕ) (ha : ∑ i, a i ≤ p) :
    m a ∈ F p := by
  rw [← (filteredPBW b p).2]
  exact Submodule.subset_span ⟨⟨a,ha⟩,rfl⟩

private theorem product_lower {p q : ℕ} (a c : Fin n → ℕ) (ha : ∑ i, a i ≤ p)
    (hc : ∑ i, c i ≤ q) : m a * m c - m (a+c) ∈ lower K L (p+q) := by
  have perm : (indices a ++ indices c).Perm (indices (a+c)) := by
    apply List.perm_iff_count.mpr
    intro i
    simp [List.count_append, count_indices]
  have len : (indices a ++ indices c).length ≤ p+q := by
    rw [List.length_append, length_indices, length_indices]
    exact Nat.add_le_add ha hc
  unfold envelopingMonomial
  rw [← prod_indices a (fun i => ι K (b i)), ← prod_indices c (fun i => ι K (b i)),
    ← prod_indices (a+c) (fun i => ι K (b i)), ← List.prod_append, ← List.map_append]
  generalize p+q = d at len ⊢
  cases d with
  | zero =>
    have hnil := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero len)
    rw [hnil] at perm ⊢
    rw [perm.symm.eq_nil, sub_self]
    exact Submodule.zero_mem _
  | succ d => exact envelopingWord_sub_mem_of_perm b perm len

/-- The degreewise multiplication rule on symbols, including degree zero. -/
theorem symbol_mul {p q : ℕ} {x y : U} (hx : x ∈ F p) (hy : y ∈ F q) :
    symbol b (p+q) (x*y) = symbol b p x * symbol b q y := by
  rw [← (filteredPBW b p).2] at hx
  rw [← (filteredPBW b q).2] at hy
  induction hx using Submodule.span_induction with
  | mem _ hu =>
    obtain ⟨⟨a,ha⟩,rfl⟩ := hu
    induction hy using Submodule.span_induction with
    | mem _ hv =>
      obtain ⟨⟨c,hc⟩,rfl⟩ := hv
      have e := symbol_lower b (product_lower b a c ha hc)
      rw [map_sub, sub_eq_zero] at e
      change symbol b (p+q) (m a * m c) = symbol b p (m a) * symbol b q (m c)
      have hd : ∑ i, (a + c) i = (∑ i, a i) + (∑ i, c i) := Finset.sum_add_distrib
      rw [e, symbol_monomial, symbol_monomial, symbol_monomial, hd]
      split_ifs <;> first | omega | simp [symBasis_mul]
    | zero => simp
    | add u v _ _ hu hv => rw [mul_add, map_add, map_add, mul_add, hu, hv]
    | smul k u _ hu => rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, hu]
  | zero => simp
  | add u v _ _ hu hv => rw [add_mul, map_add, map_add, add_mul, hu, hv]
  | smul k u _ hu => rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, hu]

/-- A representative of the symbol of `x` differs from `x` by lower degree. -/
theorem sub_symbol_mem {p : ℕ} {x : U} (hx : x ∈ F p) :
    x - (symBasis b).equiv (envelopingBasis b) (Equiv.refl _) (symbol b p x) ∈ lower K L p := by
  rw [← (filteredPBW b p).2] at hx
  induction hx using Submodule.span_induction with
  | mem _ ha =>
    obtain ⟨⟨a,ha⟩,rfl⟩ := ha
    dsimp only
    rw [symbol_monomial]
    split
    · simp [Basis.equiv_apply]
    · rw [map_zero, sub_zero]
      cases p with
      | zero => omega
      | succ d => exact mono_mem b a (by omega)
  | zero => simp
  | add u v _ _ hu hv =>
    rw [map_add, map_add, add_sub_add_comm]
    exact Submodule.add_mem _ hu hv
  | smul k u _ hu =>
    rw [map_smul, map_smul, ← smul_sub]
    exact Submodule.smul_mem _ _ hu

/-- The kernel on the filtered piece consists exactly of the lower terms. -/
theorem symbol_eq_zero_iff {p : ℕ} {x : U} (hx : x ∈ F p) :
    symbol b p x = 0 ↔ x ∈ lower K L p := by
  refine ⟨fun h => ?_, symbol_lower b⟩
  simpa only [h, map_zero, sub_zero] using sub_symbol_mem b hx

/-- The homogeneous degree-`p` part of the symmetric algebra in monomial coordinates. -/
def homogeneous (p : ℕ) : Submodule K (SymmetricAlgebra K L) :=
  Submodule.span K (Set.range fun a : {a : Fin n → ℕ // ∑ i, a i = p} => symBasis b a.val)

/-- Every homogeneous tensor lifts to a word combination of the same degree. -/
theorem range_symbol (p : ℕ) :
    LinearMap.range ((symbol b p).domRestrict (F p)) = homogeneous b p := by
  apply le_antisymm
  · rintro _ ⟨⟨x,hx⟩,rfl⟩
    change symbol b p x ∈ homogeneous b p
    rw [← (filteredPBW b p).2] at hx
    induction hx using Submodule.span_induction with
    | mem _ ha =>
      obtain ⟨⟨a,ha⟩,rfl⟩ := ha
      rw [symbol_monomial]
      split
      · rename_i he
        exact Submodule.subset_span ⟨⟨a,he⟩,rfl⟩
      · exact Submodule.zero_mem _
    | zero => simp
    | add u v _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
    | smul k u _ hu => rw [map_smul]; exact Submodule.smul_mem _ k hu
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨a,ha⟩,rfl⟩
    exact ⟨⟨m a, mono_mem b a ha.le⟩, by change symbol b p (m a) = _; simp [ha]⟩

/-- Graded PBW in degree `p`. The inverse sends a symmetric monomial to
its ordered representative modulo lower words. See `symbol_mul` for the
multiplicative compatibility across degrees. -/
def gradedEquiv (p : ℕ) :
    ((F p) ⧸ (lower K L p).comap (F p).subtype) ≃ₗ[K] homogeneous b p :=
  let f := (symbol b p).domRestrict (F p)
  let e : (lower K L p).comap (F p).subtype = LinearMap.ker f :=
    Submodule.ext fun x => (symbol_eq_zero_iff b x.property).symm
  (Submodule.quotEquivOfEq _ _ e).trans
    (f.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ (range_symbol b p)))

/-- Evaluating the graded equivalence on a class gives its principal symbol. -/
@[simp] theorem gradedEquiv_apply (p : ℕ) (x : F p) :
    (gradedEquiv b p (Submodule.Quotient.mk x) : SymmetricAlgebra K L) = symbol b p x := rfl

/-- The filtration is exhaustive, including for infinite-dimensional `L`. -/
theorem exists_filtered (x : U) : ∃ p, x ∈ F p := by
  have mono : Monotone F := fun _ _ h =>
    pow_le_pow_right' (show (1 : Submodule K U) ≤ 1 ⊔ (ι K (L := L)).toLinearMap.range
      from le_sup_left) h
  rw [← Submodule.mem_iSup_of_directed F mono.directed_le]
  have e : (⊤ : Submodule K U) ≤ ⨆ p, F p := by
    rw [← span_word_eq_top K L]
    apply Submodule.span_le.mpr
    rintro _ ⟨xs,rfl⟩
    exact Submodule.mem_iSup_of_mem xs.length (envelopingWord_mem xs)
  exact e Submodule.mem_top

/-- Every nonzero element has a nonvanishing top symbol. -/
theorem exists_symbol_ne_zero {x : U} (hx : x ≠ 0) :
    ∃ p, x ∈ F p ∧ symbol b p x ≠ 0 := by
  classical
  have h := exists_filtered x
  refine ⟨Nat.find h, Nat.find_spec h, fun hz => ?_⟩
  have hlow := (symbol_eq_zero_iff b (Nat.find_spec h)).mp hz
  generalize he : Nat.find h = d at hlow
  cases d with
  | zero => exact hx hlow
  | succ d =>
    have le : Nat.find h ≤ d := Nat.find_min' h hlow
    omega

/-- U(L) has no zero divisors for a finite-dimensional Lie algebra over any
field. The top symbol of a product is a product in the symmetric algebra. -/
theorem noZeroDivisors (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] : NoZeroDivisors (UniversalEnvelopingAlgebra K L) := by
  constructor
  intro x y h
  by_contra! hn
  let e := Module.finBasis K L
  obtain ⟨p,hp,hx⟩ := exists_symbol_ne_zero e hn.1
  obtain ⟨q,hq,hy⟩ := exists_symbol_ne_zero e hn.2
  exact mul_ne_zero hx hy (by rw [← symbol_mul e hp hq, h, map_zero])

/-- A linear word has precisely its generating vector as principal symbol. -/
theorem symbol_generator (x : L) :
    symbol b 1 (ι K x) = SymmetricAlgebra.ι K L x := by
  suffices (symbol b 1).comp (ι K (L := L)).toLinearMap = SymmetricAlgebra.ι K L from
    DFunLike.congr_fun this x
  apply b.ext
  intro i
  let a : Fin n → ℕ := Pi.single i 1
  have e : indices a = [i] := by
    have eq : a = fun j => [i].count j := by
      ext j
      by_cases h : i = j
      · subst j; simp [a]
      · simp [a, h, Ne.symm h]
    rw [eq]
    exact indices_count ⟨[i], by simp⟩
  have gen : m a = ι K (b i) := by
    unfold envelopingMonomial
    rw [← prod_indices a (fun j => ι K (b j)), e]
    simp
  change symbol b 1 (ι K (b i)) = _
  have ha : ∑ i, a i = 1 := by rw [← length_indices, e]; rfl
  rw [← gen, symbol_monomial, ite_eq_left ha, symBasis_eq]
  have hc : Finsupp.equivFunOnFinite.symm a = Finsupp.single i 1 :=
    by ext; simp [a, Finsupp.single_apply]
  rw [hc]
  exact SymmetricAlgebra.equivMvPolynomial_symm_X b i

/-- The class of any word of length `p` maps to the symmetric product
of its letters, independently of the basis used to construct the map. -/
theorem symbol_word (xs : List L) :
    symbol b xs.length (xs.map (ι K)).prod = (xs.map (SymmetricAlgebra.ι K L)).prod := by
  induction xs with
  | nil =>
    have e : indices (0 : Fin n → ℕ) = [] := List.length_eq_zero_iff.mp (by simp [length_indices])
    have empty : m 0 = 1 := by
      unfold envelopingMonomial
      rw [← prod_indices 0 (fun j => ι K (b j)), e]
      rfl
    simp only [List.length_nil, List.map_nil, List.prod_nil]
    rw [← empty, symbol_monomial, symBasis_eq]
    have h0 : Finsupp.equivFunOnFinite.symm (0 : Fin n → ℕ) = 0 := by ext; simp
    simp [h0]
  | cons x xs ih =>
    have hx : ι K x ∈ F 1 := by simpa using envelopingWord_mem (K := K) [x]
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, List.length_cons,
      Nat.add_comm, symbol_mul b hx (envelopingWord_mem xs), symbol_generator, ih]

end CatLib.LieTheory.PBW
