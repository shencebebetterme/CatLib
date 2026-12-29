/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:45:17 +08:00
-/
module

public import CatLib.Models.RepS3.Symbols
public import CatLib.FusionCategory.Matrix.Monoidal
import CatLib.FusionCategory.FSymbol.AdmissiblePentagon

/-! # Verification of the three associators
The identities are checked coefficient by coefficient before evaluating the
cube root. The checks on all 1-by-1 and 3-by-3 blocks use the same formula.
-/

@[expose] public section
namespace CatLib.RepS3.Symbols
open FSymbol Term

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem pentagonInt : ∀ a b c d e x p q t,
    N a b x → N x c p → N p d e → N c d q → N b q t → N a t e →
    Check (mul ⟨2,0⟩ ((numerator x c d e p q).mul (numerator a b q e x t)))
      (fun r => ((numerator a b c p x r).mul (numerator a r d e p t)).mul
        (numerator b c d t r q)) := by decide +kernel

private theorem rows : ∀ a b c d x y,
    Check (if x = y ∧ N a b x ∧ N x c d then ⟨4,0⟩ else ⟨0,0⟩)
      (fun r => (numerator a b c d x r).mul (numerator c b a d r y).bar) := by decide +kernel

private theorem columns : ∀ a b c d x y,
    Check (if x = y ∧ N b c x ∧ N a x d then ⟨4,0⟩ else ⟨0,0⟩)
      (fun r => (numerator c b a d x r).bar.mul (numerator a b c d r y)) := by decide +kernel

theorem pentagon {z : ℂ} (hz : z ^ 3 = 1) : Pentagon (symbol z) := by
  apply (supported z).pentagon_of_admissible
  intro a b c d e x p q t h₁ h₂ h₃ h₄ h₅ h₆
  have v := (pentagonInt a b c d e x p q t h₁ h₂ h₃ h₄ h₅ h₆).eval_eq z
  have two : eval z ⟨2,0⟩ = 2 := by norm_num [eval]
  simp only [eval_mul hz, two, Fin.sum_univ_three] at v
  simp only [symbol, Fin.sum_univ_three]
  linear_combination v / 8

private theorem eval_four (z : ℂ) (p : Prop) [Decidable p] :
    eval z (if p then ⟨4,0⟩ else ⟨0,0⟩) = 4 * (if p then 1 else 0) := by
  split <;> norm_num [eval]

theorem isInverse {z : ℂ} (hz : z ^ 3 = 1) : IsInverse N (symbol z) (inverse z) := by
  constructor
  · intro a b c d x y
    have h := (rows a b c d x y).eval_eq z
    simp only [eval_mul hz, eval_four, Fin.sum_univ_three] at h
    simp only [symbol, inverse, Fin.sum_univ_three]
    linear_combination -h / 4
  · intro a b c d x y
    have h := (columns a b c d x y).eval_eq z
    simp only [eval_mul hz, eval_four, Fin.sum_univ_three] at h
    simp only [symbol, inverse, Fin.sum_univ_three]
    linear_combination -h / 4

theorem coherent {z : ℂ} (hz : z ^ 3 = 1) :
    FusionMat.Coherent N (symbol z) (inverse z) 0 :=
  ⟨supported z, pentagon hz, isInverse hz, normalized z, unit_left, unit_right⟩

end CatLib.RepS3.Symbols
