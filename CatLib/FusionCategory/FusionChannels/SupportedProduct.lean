/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:31:17 +08:00
-/
module

public import CatLib.FusionCategory.FusionChannels.Algebra
public import Mathlib.Analysis.Complex.Basic

/-! # Testing associativity on internal channels

For real orthogonal recoupling, the change of basis preserves the
squared norm of the multiplication vector. If both trees have equal
squared norm, agreement on the support of the first tree forces
agreement on every channel, even those outside the algebra.
-/

@[expose] public section
namespace CatLib.FusionChannels.Multiplication
open scoped ComplexConjugate
open Finset
set_option maxHeartbeats 900000
variable {I : Type} [Fintype I] [DecidableEq I] {N : FusionChannels I}
    (P : N.Multiplication ℂ) (A : N.Recoupling ℂ)

private theorem sum_norm (r : I → ℂ) (f : I → I → ℂ)
    (orth : ∀ i j, (∑ a, f a i * conj (f a j)) * (r i * conj (r j)) =
      if i = j then r i * conj (r i) else 0) :
    ∑ a, Complex.normSq (∑ i, f a i * r i) = ∑ i, Complex.normSq (r i) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,← Complex.mul_conj,map_sum,map_mul,sum_mul,mul_sum]
  simp_rw [show ∀ a i j, f a i * r i * (conj (f a j) * conj (r j)) =
      f a i * conj (f a j) * (r i * conj (r j)) from fun _ _ _ => by ring]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp_rw [← sum_mul,orth]
  simp

omit [DecidableEq I] in
private theorem supported_eq (l r : I → ℂ) (h : ∀ i, l i ≠ 0 → l i = r i)
    (sum : ∑ i, Complex.normSq (l i) = ∑ i, Complex.normSq (r i)) (x : I) : l x = r x := by
  have bound (i : I) (_ : i ∈ univ) : Complex.normSq (l i) ≤ Complex.normSq (r i) := by
    by_cases hz : l i = 0
    · rw [hz,map_zero]
      exact Complex.normSq_nonneg _
    · exact le_of_eq (congrArg _ (h i hz))
  have t := (sum_eq_sum_iff_of_le bound).mp sum x (mem_univ x)
  by_cases hz : l x = 0
  · rw [hz,map_zero] at t
    exact hz.trans (Complex.normSq_eq_zero.mp t.symm).symm
  exact h x hz

theorem associative_of_support
    (real : ∀ a b c d x y, conj (A.F a b c d x y) = A.F a b c d x y)
    (norm : ∀ a ∈ P.supp, ∀ b ∈ P.supp, ∀ c ∈ P.supp, ∀ d ∈ P.supp,
      ∑ x ∈ P.supp, Complex.normSq (P.m a b x * P.m x c d) =
      ∑ y ∈ P.supp, Complex.normSq (P.m b c y * P.m a y d))
    (check : ∀ a ∈ P.supp, ∀ b ∈ P.supp, ∀ c ∈ P.supp, ∀ d ∈ P.supp, ∀ x ∈ P.supp,
      P.m a b x * P.m x c d ≠ 0 → P.m a b x * P.m x c d =
        ∑ y ∈ P.supp, A.F a b c d x y * (P.m b c y * P.m a y d)) :
    P.Associative A := by
  intro a b c d x
  let r (i : I) := P.m b c i * P.m a i d
  let l (i : I) := P.m a b i * P.m i c d
  have rs (i : I) (h : r i ≠ 0) := P.support (left_ne_zero_of_mul h)
  apply supported_eq l (fun t => ∑ i, A.F a b c d t i * r i) _ _ x
  · intro i hi
    obtain ⟨ha,hb,he,_⟩ := P.support (left_ne_zero_of_mul hi)
    obtain ⟨_,hc,hd,_⟩ := P.support (right_ne_zero_of_mul hi)
    refine (check a ha b hb c hc d hd i he hi).trans (sum_subset (subset_univ _) ?_)
    intro j _ out
    have z : r j = 0 := by_contra fun h => out (rs j h).2.2.1
    exact mul_eq_zero_of_right _ z
  · rw [sum_norm r (A.F a b c d)]
    · by_cases ok : a ∈ P.supp ∧ b ∈ P.supp ∧ c ∈ P.supp ∧ d ∈ P.supp
      · refine Eq.trans (sum_subset (subset_univ P.supp) ?_).symm ?_
        · intro j _ out
          have z : l j = 0 := by_contra fun h => out (P.support (left_ne_zero_of_mul h)).2.2.1
          rw [z,map_zero]
        refine (norm a ok.1 b ok.2.1 c ok.2.2.1 d ok.2.2.2).trans (sum_subset (subset_univ _) ?_)
        intro j _ out
        have z : r j = 0 := by_contra fun h => out (rs j h).2.2.1
        exact (congrArg Complex.normSq z).trans (map_zero _)
      apply sum_congr rfl
      intro i _
      have z : l i = 0 := by
        by_contra h
        obtain ⟨ha,hb,_⟩ := P.support (left_ne_zero_of_mul h)
        obtain ⟨_,hc,hd,_⟩ := P.support (right_ne_zero_of_mul h)
        exact ok ⟨ha,hb,hc,hd⟩
      have w : r i = 0 := by
        by_contra h
        obtain ⟨hb,hc,_⟩ := rs i h
        obtain ⟨ha,_,hd,_⟩ := P.support (right_ne_zero_of_mul h)
        exact ok ⟨ha,hb,hc,hd⟩
      rw [z,w]
    · intro i j
      simp_rw [real,A.columns]
      by_cases e : i = j
      · subst j
        by_cases z : r i = 0
        · simp [z]
        have hi := (rs i z).2.2.2
        have hj := (P.support (right_ne_zero_of_mul z)).2.2.2
        simp [hi,hj]
      simp [e]

end CatLib.FusionChannels.Multiplication
