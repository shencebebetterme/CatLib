/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:53:13 +08:00
-/
module

public import CatLib.Models.RankFour.SPrime.Symbols
public import CatLib.FusionCategory.Matrix.Monoidal
import CatLib.FusionCategory.FSymbol.AdmissiblePentagon

/-! # The S′ pentagon and the inverse associator

Integer calculations in the power basis suffice for every specialization.
The fusion-path conditions are checked as soon as the relevant labels
are fixed, before considering the next edge of the fusion tree.
-/

@[expose] public section
namespace CatLib.RankFour.SPrime.Symbols
open FSymbol Cycl

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem pentagonInt : ∀ a b x, allows a b x → ∀ c p, allows x c p →
    ∀ d e, allows p d e → ∀ q, allows c d q → ∀ t, allows b q t → allows a t e →
    Check (mul ⟨2,0,0,0⟩ ((entry false x c d e p q).mul (entry false a b q e x t)))
      (fun r => ((entry false a b c p x r).mul (entry false a r d e p t)).mul
        (entry false b c d t r q)) := by decide +kernel

private theorem rows : ∀ a b c d x y,
    Check (if x = y ∧ allows a b x ∧ allows x c d then ⟨4,0,0,0⟩ else ⟨0,0,0,0⟩)
      (fun r => (entry false a b c d x r).mul (entry true a b c d y r)) := by decide +kernel

private theorem columns : ∀ a b c d x y,
    Check (if x = y ∧ allows b c x ∧ allows a x d then ⟨4,0,0,0⟩ else ⟨0,0,0,0⟩)
      (fun r => (entry true a b c d r x).mul (entry false a b c d r y)) := by decide +kernel

theorem pentagon {z : ℂ} (hz : z ^ 4 = -1) : Pentagon (symbol z) := by
  apply (supported z).pentagon_of_admissible
  intro a b c d e x p q t h₁ h₂ h₃ h₄ h₅ h₆
  have v := (pentagonInt a b x h₁ c p h₂ d e h₃ q h₄ t h₅ h₆).eval_eq z
  have two : eval z ⟨2,0,0,0⟩ = 2 := by norm_num [eval]
  simp only [eval_mul hz, two, Fin.sum_univ_four] at v
  simp only [symbol, Fin.sum_univ_four]
  linear_combination v / 8

private theorem eval_four (z : ℂ) (p : Prop) [Decidable p] :
    eval z (if p then ⟨4,0,0,0⟩ else ⟨0,0,0,0⟩) = 4 * (if p then 1 else 0) := by
  split <;> norm_num [eval]

theorem isInverse {z : ℂ} (hz : z ^ 4 = -1) : IsInverse allows (symbol z) (inverse z) := by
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

theorem coherent {z : ℂ} (hz : z ^ 4 = -1) :
    FusionMat.Coherent allows (symbol z) (inverse z) 0 :=
  ⟨supported z, pentagon hz, isInverse hz, normalized z, unit_left, unit_right⟩

end CatLib.RankFour.SPrime.Symbols
