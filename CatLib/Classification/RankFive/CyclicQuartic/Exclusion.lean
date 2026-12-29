/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:32:37 +08:00
-/
module

public import CatLib.Classification.RankFive.CyclicQuartic.Determinant

/-!
# The cyclic quartic obstruction is impossible

The admissible Fourier squares and opposite-pair products must survive
two independent integral square tests. Every possible tuple fails at
least one of them. Only the common Fourier bounds and the distinction
of the quadratic field of radicand two are used, with no restrictions
on odd ramification.

Compare S. Palcoux, *Grothendieck rings of complex fusion categories:
rank 5*, hexagon:2611.00986v3, §6.3, pp. 12–13.
-/

@[expose] public section
namespace CatLib.RankFive.CyclicQuartic
open QuarticTrace

variable {f g r A : ℕ} {q α : Fin 4 → ℝ}

/-- Exclusion of the cyclic case in the quartic descent argument. -/
theorem Data.impossible (h : Data f g r A q α) : False := by
  obtain ⟨u,sq,lt,test⟩ := h.products_test
  obtain ⟨C,H,P,Q,x,y,c,e,p⟩ := h.opposite sq
  have upperC : C ≤ (A^2+u)/8 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 8)).mpr
    rw [mul_comm]
    exact p.sum_bound.le
  have upperH : H ≤ min ((A^2-u)^2/256) (C^2/4) := by
    apply le_min
    · apply (Nat.le_div_iff_mul_le (by decide : 0 < 256)).mpr
      rw [mul_comm]
      exact p.norm_bound lt
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    rw [mul_comm]
    exact p.square_bound
  unfold productsTest at test
  have sum := List.all_eq_true.mp test C (mem_progression upperC c)
  simp only [ite_eq_left p.sum_bound] at sum
  have product := List.all_eq_true.mp sum H (mem_progression upperH e)
  simp only [ite_eq_left (And.intro p.positive p.square_bound),p.determinant_test] at product
  contradiction

end CatLib.RankFive.CyclicQuartic
