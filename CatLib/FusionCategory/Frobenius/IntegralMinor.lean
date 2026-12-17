/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 02:01:02 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PermutationStraightening
public import CatLib.FusionCategory.Frobenius.IntegralPolarization

/-! # Integral spanning by place permutations for several colors

Tensor the minors using the pointwise partial order on the tuple of
lexicographic keys. Reverse induction recovers each coefficient in the
valuation ring without division. This includes zero occurrences of a color.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.PlacePermutation
open Finset Equiv
open scoped NNReal Classical
set_option maxHeartbeats 600000

variable {I : Type*} [Fintype I] {d n : I → ℕ}
variable {K : Type*} [Field K] {w : AbsoluteValue K ℝ≥0}

abbrev Words (d n : I → ℕ) := ∀ i, Word (d i) (n i)
abbrev Perms (n : I → ℕ) := ∀ i, Perm (Fin (n i))
abbrev Goods (d n : I → ℕ) := ∀ i, Good (d i) (n i)

def tensorOp (K : Type*) [Field K] (d : I → ℕ) (σ : Perms n) :
    Matrix (Words d n) (Words d n) K :=
  Matrix.of fun b c => ∏ i, op K (d i) (σ i) (b i) (c i)

def retainedOp (K : Type*) [Field K] (σ : Goods d n) :=
  tensorOp K d (n := n) (fun i => (σ i).val)

theorem tensor_straightening (σ : Perms n) :
    tensorOp K d σ ∈ Submodule.span K (Set.range (retainedOp (d := d) (n := n) K)) := by
  have h (i : I) := (Submodule.mem_span_range_iff_exists_fun K).mp (span_good K (d i) (σ i))
  choose a ha using h
  apply (Submodule.mem_span_range_iff_exists_fun K).mpr
  refine ⟨fun τ => ∏ i, a i (τ i), ?_⟩
  ext b c
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, retainedOp, tensorOp, Matrix.of_apply]
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (τ : Good (d i) (n i)) => a i τ * op K (d i) τ.val (b i) (c i))]
  refine prod_congr rfl fun i _ => ?_
  simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, basisOp] using
    congrArg (fun A => A (b i) (c i)) (ha i)

def keys (σ : Goods d n) : ∀ i, Lex (Fin (n i) → Fin (n i)) := fun i => key (σ i).val

omit [Fintype I] in
theorem keys_injective : Function.Injective (keys (d := d) (n := n)) := by
  intro σ τ h
  exact funext fun i => Subtype.ext (key_injective (congrFun h i))

theorem tensor_pivot (σ : Goods d n) :
    ∃ b c : Words d n, retainedOp K σ b c = 1 ∧
      ∀ τ : Goods d n, retainedOp K τ b c ≠ 0 →
        keys σ ≤ keys τ ∧ retainedOp K τ b c = 1 := by
  choose b c hb hm using fun i => pivot (σ i).property
  refine ⟨b, c, prod_eq_one fun i _ => ite_eq_left (hb i), fun τ ht => ?_⟩
  have h (i : I) : b i ∘ (τ i).val = c i := by
    by_contra hn
    exact ht (prod_eq_zero (mem_univ i) (ite_eq_right hn))
  exact ⟨fun i => hm i _ (h i), prod_eq_one fun i _ => ite_eq_left (h i)⟩

theorem integral_coefficients (hw : IsNonarchimedean w) (a : Goods d n → K)
    (ha : ∀ b c, w ((∑ σ, a σ • retainedOp K σ) b c) ≤ 1) (σ : Goods d n) :
    w (a σ) ≤ 1 := by
  induction σ using (InvImage.wf (keys (d := d) (n := n)) wellFounded_gt).induction with
  | h σ ih =>
    obtain ⟨b, c, hσ, hp⟩ := tensor_pivot (K := K) σ
    let f (τ : Goods d n) := a τ * retainedOp K τ b c
    have htotal : w (∑ τ, f τ) ≤ 1 := by
      simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using ha b c
    have hrest : w (∑ τ ∈ univ.erase σ, f τ) ≤ 1 := by
      refine Polarization.sum_unit hw fun τ hτ => ?_
      by_cases h0 : retainedOp K τ b c = 0
      · simp [f, h0]
      obtain ⟨hle, he⟩ := hp τ h0
      rw [show f τ = a τ by simp [f, he]]
      exact ih τ (lt_of_le_of_ne hle (keys_injective.ne (ne_of_mem_erase hτ).symm))
    have hneg (x : K) : w (-x) = w x := by
      refine (pow_left_inj₀ (by positivity) (by positivity) (by decide : (2 : ℕ) ≠ 0)).mp ?_
      rw [← map_pow, ← map_pow, neg_sq]
    have eq : a σ = ∑ τ, f τ + -(∑ τ ∈ univ.erase σ, f τ) := by
      rw [← add_sum_erase _ _ (mem_univ σ), add_neg_cancel_right]
      simp [f, hσ]
    rw [eq]
    exact (hw _ _).trans (max_le htotal ((hneg _).le.trans hrest))

theorem integral_span (hw : IsNonarchimedean w)
    {M : Matrix (Words d n) (Words d n) K}
    (hs : M ∈ Submodule.span K (Set.range (tensorOp (n := n) K d)))
    (hm : ∀ b c, w (M b c) ≤ 1) :
    ∃ a : Goods d n → K, (∀ σ, w (a σ) ≤ 1) ∧ ∑ σ, a σ • retainedOp K σ = M := by
  have le : Submodule.span K (Set.range (tensorOp (n := n) K d)) ≤
      Submodule.span K (Set.range (retainedOp (d := d) (n := n) K)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨σ, rfl⟩
    exact tensor_straightening σ
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (le hs)
  exact ⟨a, integral_coefficients hw a hm, rfl⟩

theorem integral_evaluation (hw : IsNonarchimedean w)
    {M : Matrix (Words d n) (Words d n) K}
    (hs : M ∈ Submodule.span K (Set.range (tensorOp (n := n) K d)))
    (hm : ∀ b c, w (M b c) ≤ 1)
    (L : Matrix (Words d n) (Words d n) K →ₗ[K] K)
    (hL : ∀ σ, w (L (tensorOp K d (n := n) σ)) ≤ 1) : w (L M) ≤ 1 := by
  obtain ⟨a, ha, rfl⟩ := integral_span hw hs hm
  rw [map_sum]
  refine Polarization.sum_unit hw fun σ _ => ?_
  rw [map_smul, smul_eq_mul, map_mul]
  exact mul_le_one' (ha σ) (hL _)

end CatLib.Frobenius.PlacePermutation
