/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:14:28 +08:00
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Analysis.SpecificLimits.Normed

/-! # Dimension of a family acting by permutations of words

For Lemma 2.1 of Hexagon 2612.01644v2, use the Gram matrix indexed by
permutations of `n` positions. Its entries count words on which the two
permutations agree. Their squares count agreements on ordered pairs of
words. For each histogram of letter pairs, a row sum on that histogram
is at most `n!`, by the orbit calculation below.

Cauchy–Schwarz on the nonzero eigenvalues bounds the Gram rank from
below. If a linear family realizes all word permutations, its dimension
bounds the same rank from above. Counting histograms by a polynomial
of degree `h²` suffices for the exact limiting bound on the alphabet size.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open Matrix Module
open scoped Classical BigOperators
set_option maxHeartbeats 700000

namespace PermutationSpan

private theorem trace_sq_le {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℂ} (hA : A.IsHermitian) :
    A.trace.re ^ 2 ≤ A.rank * (A * A).trace.re := by
  have eq : (A * A).trace.re = ∑ i, hA.eigenvalues i ^ 2 := by
    conv_lhs => rw [hA.spectral_theorem]
    rw [← map_mul, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
      Unitary.coe_star_mul_self, one_mul, diagonal_mul_diagonal, trace_diagonal]
    simp [Complex.re_sum, sq]
  let nz := Finset.univ.filter (fun i => hA.eigenvalues i ≠ 0)
  have dim : A.rank = nz.card := by
    rw [hA.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  have e1 : A.trace.re = ∑ i ∈ nz, hA.eigenvalues i := by
    rw [hA.trace_eq_sum_eigenvalues, Complex.re_sum]
    simp [nz, Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => by by_cases hi : hA.eigenvalues i = 0 <;> simp [hi]
  have e2 : (∑ i, hA.eigenvalues i ^ 2) = ∑ i ∈ nz, hA.eigenvalues i ^ 2 := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => by by_cases hi : hA.eigenvalues i = 0 <;> simp [hi]
  rw [eq, dim, e1, e2]
  exact sq_sum_le_card_mul_sum_sq

variable {ι : Type*} [Fintype ι] {n : ℕ}
local notation "G" => Equiv.Perm (Fin n)

private def content (x : Fin n → ι) (a : ι) : Fin (n+1) :=
  ⟨Fintype.card {i // x i = a}, Nat.lt_succ_of_le ((Fintype.card_subtype_le _).trans
    (Fintype.card_fin n).le)⟩

omit [Fintype ι] in
private theorem same_content {x y : Fin n → ι} (h : content x = content y) :
    ∃ g : G, x = y ∘ g := by
  let e (a : ι) : {i // x i = a} ≃ {i // y i = a} :=
    Fintype.equivOfCardEq (congrArg Fin.val (congrFun h a))
  exact ⟨Equiv.ofFiberEquiv e, funext fun i => (Equiv.ofFiberEquiv_map e i).symm⟩

private theorem per_content (g : G) (c : ι → Fin (n+1)) :
    (∑ x : Fin n → ι with content x = c,
      ∑ h : G, if x ∘ g = x ∘ h then 1 else 0 : ℕ) ≤ Fintype.card G := by
  by_cases hc : ∃ y : Fin n → ι, content y = c
  · obtain ⟨y, rfl⟩ := hc
    have eq (x : Fin n → ι) (hx : content x = content y) :
        (∑ h : G, if x ∘ g = x ∘ h then 1 else 0 : ℕ) =
          ∑ h : G, if x ∘ g = y ∘ h then 1 else 0 := by
      obtain ⟨σ, hs⟩ := same_content hx
      refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun h => ?_
      rw [hs]
      rfl
    rw [Finset.sum_congr rfl (fun x hx => eq x (Finset.mem_filter.mp hx).2), Finset.sum_comm]
    calc
      _ ≤ ∑ _ : G, (1 : ℕ) := by
        refine Finset.sum_le_sum fun h _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        apply Finset.card_le_one.mpr
        intro x hx z hz
        have h := (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hz).2.symm
        exact (Function.Surjective.injective_comp_right g.surjective) h
      _ = _ := by simp
  · simp [show ∀ y : Fin n → ι, content y ≠ c from not_exists.mp hc]

private def agree (ι : Type*) [Fintype ι] (g h : G) : ℕ :=
  ∑ x : Fin n → ι, if x ∘ g = x ∘ h then 1 else 0

private theorem agree_symm (g h : G) : agree ι g h = agree ι h g := by
  unfold agree
  simp [eq_comm]

private theorem agree_sq (g h : G) : agree ι g h ^ 2 = agree (ι × ι) g h := by
  let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => ι) (fun _ => ι)
  unfold agree
  rw [sq, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_equiv e _ _ fun x => ?_
  let f (a : Fin n) := (x a).1
  let t (a : Fin n) := (x a).2
  have eq : x ∘ g = x ∘ h ↔ f ∘ g = f ∘ h ∧ t ∘ g = t ∘ h := by
    refine ⟨fun q => ⟨congrArg (fun p => Prod.fst ∘ p) q, congrArg (fun p => Prod.snd ∘ p) q⟩, ?_⟩
    rintro ⟨a, b⟩
    exact funext fun i => Prod.ext (congrFun a i) (congrFun b i)
  change _ = (if f ∘ g = f ∘ h then 1 else 0) * (if t ∘ g = t ∘ h then 1 else 0)
  simp only [eq]
  by_cases hf : f ∘ g = f ∘ h <;> by_cases ht : t ∘ g = t ∘ h <;> simp [hf, ht]

private theorem agree_sum (g : G) :
    (∑ h : G, agree ι g h) ≤ (n + 1) ^ Fintype.card ι * Fintype.card G := by
  unfold agree
  rw [Finset.sum_comm, ← Finset.sum_fiberwise _ content]
  calc
    _ ≤ ∑ _ : ι → Fin (n+1), Fintype.card G :=
      Finset.sum_le_sum fun c _ => per_content g c
    _ = _ := by simp

private def gram (ι : Type*) [Fintype ι] (n : ℕ) :
    Matrix (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n)) ℂ :=
  Matrix.of fun g h => (agree ι g h : ℂ)

private theorem hermitian : (gram ι n).IsHermitian := by
  apply Matrix.ext
  intro g h
  simp [gram, agree_symm (ι := ι) h g]

private theorem trace_gram :
    (gram ι n).trace.re = (Fintype.card G : ℝ) * (Fintype.card ι : ℝ) ^ n := by
  simp [Matrix.trace, gram, agree, ← Nat.cast_pow]

private theorem gram_square :
    (gram ι n * gram ι n).trace.re ≤
      (Fintype.card G : ℝ) ^ 2 * (n + 1 : ℝ) ^ (Fintype.card ι ^ 2) := by
  have eq (g h : G) :
      ((gram ι n) g h * (gram ι n) h g).re = (agree (ι × ι) g h : ℝ) := by
    rw [← agree_sq, gram, Matrix.of_apply, Matrix.of_apply, agree_symm h g]
    simp [sq]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum, eq]
  have le : (∑ g : G, ∑ h : G, agree (ι × ι) g h) ≤
      (Fintype.card G) ^ 2 * (n + 1) ^ (Fintype.card ι ^ 2) := by
    calc
      _ ≤ ∑ _ : G, (n+1) ^ Fintype.card (ι × ι) * Fintype.card G :=
        Finset.sum_le_sum fun g _ => agree_sum g
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul,
        Fintype.card_prod, sq]; ac_rfl
  exact_mod_cast le

/-- The rank of the Gram matrix is exponentially large, with only a polynomial loss. -/
private theorem gram_bound : (Fintype.card ι : ℝ) ^ (2*n) ≤
    (gram ι n).rank * (n + 1 : ℝ) ^ (Fintype.card ι ^ 2) := by
  have h := trace_sq_le (hermitian (ι := ι) (n := n))
  rw [trace_gram, mul_pow] at h
  have f := h.trans (mul_le_mul_of_nonneg_left gram_square (Nat.cast_nonneg _))
  rw [← pow_mul, Nat.mul_comm n, mul_left_comm] at f
  exact le_of_mul_le_mul_left f (by positivity)

/-- Any linear family realizing all permutations of the positions of
words of length `n` has dimension at least `h^(2n)/(n+1)^(h²)`. -/
theorem dimension_bound {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (L : (Fin n → ι) → (Fin n → ι) → (V →ₗ[ℂ] ℂ))
    (h : ∀ g : G, ∃ v : V, ∀ x y, L x y v = if x ∘ g = y then 1 else 0) :
    (Fintype.card ι : ℝ) ^ (2*n) ≤
      (finrank ℂ V : ℝ) * (n + 1 : ℝ) ^ (Fintype.card ι ^ 2) := by
  let T : V →ₗ[ℂ] (G → ℂ) := LinearMap.pi fun g => ∑ x : Fin n → ι, L x (x ∘ g)
  have le : Submodule.span ℂ (Set.range (gram ι n).col) ≤ LinearMap.range T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    obtain ⟨v, hv⟩ := h g
    refine ⟨v, funext fun t => ?_⟩
    change (∑ x : Fin n → ι, L x (x ∘ t)) v = (agree ι t g : ℂ)
    rw [agree_symm]
    simp [LinearMap.sum_apply, hv, agree]
  have hr : (gram ι n).rank ≤ finrank ℂ V := by
    rw [Matrix.rank_eq_finrank_span_cols]
    exact (Submodule.finrank_mono le).trans (LinearMap.finrank_range_le T)
  exact gram_bound.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr) (by positivity))

/-- The polynomial loss disappears from the comparison of exponential growth. -/
theorem growth_bound {h d : ℝ} (hd : 0 ≤ d) (r : ℕ)
    (hpow : ∀ n : ℕ, h ^ (2*n) ≤ d ^ (2*n) * (n + 1 : ℝ) ^ r) : h ≤ d := by
  by_contra! hlt
  have hp : 0 < h := hd.trans_lt hlt
  let x := (d / h) ^ 2
  have hx : x < 1 := pow_lt_one₀ (div_nonneg hd hp.le) ((div_lt_one hp).mpr hlt) (by decide)
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one r (show 0 ≤ x from sq_nonneg _) hx
  obtain ⟨n, hn, hn'⟩ := (Filter.eventually_ge_atTop 1 |>.and
    (ht.eventually (gt_mem_nhds (show (0 : ℝ) < (2 ^ r : ℝ)⁻¹ by positivity)))).exists
  have lhs : (1 : ℝ) ≤ x ^ n * (n + 1 : ℝ) ^ r := by
    rw [show x = (d / h) ^ 2 from rfl, ← pow_mul, div_pow, div_mul_eq_mul_div, le_div_iff₀
      (pow_pos hp _), one_mul]
    exact hpow n
  have rhs : x ^ n * (n + 1 : ℝ) ^ r ≤ (2 : ℝ) ^ r * ((n : ℝ) ^ r * x ^ n) := by
    rw [← mul_assoc, ← mul_pow, mul_comm _ (x ^ n)]
    have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
  have h2 : 0 < (2 : ℝ) ^ r := by positivity
  have hlt' := mul_lt_mul_of_pos_left hn' h2
  rw [mul_inv_cancel₀ h2.ne'] at hlt'
  exact (not_lt_of_ge (lhs.trans rhs)) hlt'

end PermutationSpan

end CatLib.Frobenius
