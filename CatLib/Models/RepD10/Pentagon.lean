/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:12:42 +08:00
-/
module

public import CatLib.Models.RepD10.Symbols
import CatLib.FusionCategory.FSymbol.AdmissiblePentagon
import Mathlib.Tactic.LinearCombination

/-! # The dihedral pentagons over the cyclic group ring

We check the integer coefficients for all admissible paths, including the
two-sided inverses. No root is distinguished, so the same calculation
works for the untwisted associator and the four nontrivial marked classes.
-/

@[expose] public section
namespace CatLib.RepD10.Symbols
open FSymbol RootTerm

set_option maxRecDepth 100000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000

private def Check (a : Term) (f : Fin 4 → Term) : Prop :=
  ∀ i, a.coeff i = (f 0).coeff i + (f 1).coeff i + (f 2).coeff i + (f 3).coeff i

private instance (a : Term) (f : Fin 4 → Term) : Decidable (Check a f) := by
  unfold Check
  infer_instance

private theorem Check.eval_eq {a : Term} {f : Fin 4 → Term} (h : Check a f) (z : ℂ) :
    eval z a = ∑ i, eval z (f i) := by
  rw [Fin.sum_univ_four]
  simp only [eval_sum, show ∀ i, a.coeff i = _ from h, Int.cast_add, add_mul,
    Finset.sum_add_distrib]

private theorem pentagonInt : ∀ a b x, N a b x → ∀ c p, N x c p →
    ∀ d e, N p d e → ∀ q, N c d q → ∀ t, N b q t → N a t e →
    Check (mul ⟨2,0⟩ ((numerator x c d e p q).mul (numerator a b q e x t)))
      (fun r => ((numerator a b c p x r).mul (numerator a r d e p t)).mul
        (numerator b c d t r q)) := by decide +kernel

private theorem rows : ∀ a b c d x y,
    Check (if x = y ∧ N a b x ∧ N x c d then ⟨4,0⟩ else ⟨0,0⟩)
      (fun r => (numerator a b c d x r).mul (invNumerator a b c d r y)) := by decide +kernel

private theorem columns : ∀ a b c d x y,
    Check (if x = y ∧ N b c x ∧ N a x d then ⟨4,0⟩ else ⟨0,0⟩)
      (fun r => (invNumerator a b c d x r).mul (numerator a b c d r y)) := by decide +kernel

theorem pentagon {z : ℂ} (hz : z ^ 5 = 1) : Pentagon (symbol z) := by
  apply (supported z).pentagon_of_admissible
  intro a b c d e x p q t h₁ h₂ h₃ h₄ h₅ h₆
  have v := (pentagonInt a b x h₁ c p h₂ d e h₃ q h₄ t h₅ h₆).eval_eq z
  have two : eval z (⟨2,0⟩ : Term) = 2 := by norm_num
  simp only [eval_mul hz, two, Fin.sum_univ_four] at v
  simp only [symbol, Fin.sum_univ_four]
  linear_combination v / 8

private theorem eval_four (z : ℂ) (p : Prop) [Decidable p] :
    eval z (if p then (⟨4,0⟩ : Term) else ⟨0,0⟩) = 4 * (if p then 1 else 0) := by
  split <;> norm_num

theorem isInverse {z : ℂ} (hz : z ^ 5 = 1) : IsInverse N (symbol z) (inverse z) := by
  constructor
  · intro a b c d x y
    have h := (rows a b c d x y).eval_eq z
    simp only [eval_mul hz, eval_four, Fin.sum_univ_four] at h
    simp only [symbol, inverse, Fin.sum_univ_four]
    linear_combination -h / 4
  · intro a b c d x y
    have h := (columns a b c d x y).eval_eq z
    simp only [eval_mul hz, eval_four, Fin.sum_univ_four] at h
    simp only [symbol, inverse, Fin.sum_univ_four]
    linear_combination -h / 4

theorem coherent {z : ℂ} (hz : z ^ 5 = 1) :
    FusionMat.Coherent N (symbol z) (inverse z) 0 :=
  ⟨supported z, pentagon hz, isInverse hz, normalized z, unit_left, unit_right⟩

end CatLib.RepD10.Symbols
