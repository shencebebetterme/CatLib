/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 11:10:51 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ChartOverlaps
public import Mathlib.RingTheory.MvPolynomial.Expand

/-! # Independence of restricted monomials over p-th powers -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

open MvPolynomial

variable {k K J : Type} [Field k] [Field K] [Algebra k K] [Fintype J]
    {p : ℕ} [Fact p.Prime] [CharP k p] [CharP K p]

def exponent (i : J → Fin p) : J →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => (i j).val

theorem off_digit {i j : J → Fin p} (ne : j ≠ i) (v : J →₀ ℕ) (a : MvPolynomial J k) :
    (monomial (exponent j) 1 * a^p).coeff (exponent i + p • v) = 0 := by
  rw [coeff_monomial_mul']
  split_ifs with le
  · rw [← map_frobenius_expand,coeff_map]
    have h : ∃ t, ¬p ∣ (exponent i + p • v - exponent j) t := by
      by_contra! h
      apply ne
      ext t
      obtain ⟨q,hq⟩ := h t
      have eq := congrArg (fun w : J →₀ ℕ => w t) (tsub_add_cancel_of_le le)
      rw [Finsupp.add_apply,hq,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at eq
      change p*q + (j t).val = (i t).val + p*v t at eq
      simpa only [Nat.mul_add_mod,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (j t).isLt,
        Nat.mod_eq_of_lt (i t).isLt] using congrArg (· % p) eq
    obtain ⟨t,h⟩ := h
    rw [coeff_expand_of_not_dvd _ h,map_zero,mul_zero]
  rfl

theorem separate_digits {a : (J → Fin p) → MvPolynomial J k}
    (e : ∑ i, monomial (exponent i) 1 * a i ^ p = 0) (i : J → Fin p) : a i = 0 := by
  ext v
  have h := congrArg (fun f : MvPolynomial J k => f.coeff (exponent i + p • v)) e
  rw [coeff_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun j _ h => off_digit h _ _),
    coeff_monomial_mul,one_mul,← map_frobenius_expand,coeff_map,
    coeff_expand_smul p (Fact.out : p.Prime).ne_zero] at h
  have z : (frobenius k p) ((a i).coeff v) = 0 := by simpa using h
  simpa using (frobenius k p).injective (z.trans (map_zero _).symm)

omit [Fact p.Prime] [CharP k p] [CharP K p] in
theorem eval_digit (z : J → K) (i : J → Fin p) :
    eval₂Hom (algebraMap k K) z (monomial (exponent i) 1) = digit z i := by
  rw [eval₂Hom_monomial,map_one,one_mul,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rfl

omit [CharP K p] in
theorem polynomial_independent {z : J → K} (ind : AlgebraicIndependent k z) :
    Independent p z (poly (algebraMap k K) z) := by
  intro a ha e i
  have b (i) : ∃ f, eval₂Hom (algebraMap k K) z f = a i := ha i
  choose f hf using b
  have inj : Injective (eval₂Hom (algebraMap k K) z) := ind
  have w : ∑ i, monomial (exponent i) 1 * f i ^ p = 0 := inj (by
    rw [map_sum,map_zero]
    simpa only [map_mul,map_pow,eval_digit,hf] using e)
  rw [← hf,separate_digits w,map_zero]

variable {z : J → K}

omit [CharP K p] [Fact p.Prime] in
theorem clear_independent {P S : Subring K} (h : Independent p z P)
    (clear : ∀ b ∈ S, ∃ d ∈ P, d ≠ 0 ∧ b * d ∈ P) :
    Independent p z S := by
  intro a ha e
  choose d hd hn m using fun i => clear (a i) (ha i)
  let t := ∏ j, d j
  have nz : t ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hn j
  have u (i) : a i * t ∈ P := by
    unfold t
    rw [← Finset.mul_prod_erase _ d (Finset.mem_univ i),← mul_assoc]
    exact P.mul_mem (m i) (P.prod_mem fun j _ => hd j)
  have eq : ∑ i, digit z i * (a i * t)^p = 0 := by
    simp_rw [mul_pow,← mul_assoc,← Finset.sum_mul,e,zero_mul]
  exact fun i => (mul_eq_zero.mp (h _ u eq i)).resolve_right nz

open IntermediateField

omit [CharP K p] in
theorem rational_independent (ind : AlgebraicIndependent k z) :
    Independent p z (adjoin k (range z)).toSubring := by
  apply clear_independent (polynomial_independent ind)
  rw [poly_eq]
  intro b hb
  obtain ⟨c,hc,d,hd,rfl⟩ := mem_adjoin_iff_div.mp hb
  by_cases h : d = 0
  · exact ⟨1,by simp,one_ne_zero,by simp [h]⟩
  exact ⟨d,hd,h,by rw [div_mul_cancel₀ _ h]; exact hc⟩

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
