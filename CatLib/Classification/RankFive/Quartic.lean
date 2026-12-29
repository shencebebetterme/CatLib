/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:51:17 +08:00
-/
module

public import CatLib.Classification.RankFive.Quartic.Bounds
public import CatLib.Classification.RankFive.Quartic.Cycle
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Excluding the quartic orbit in rank-five descent

The ordinary matrix on a four-element orbit has signed roots whose
cyclic correlations are prescribed by the remaining weight. The
order-four Fourier estimate is incompatible with the positive character.
No hypothesis on the degree or the group law of the permutation image
is needed.
-/

@[expose] public section
namespace CatLib.RankFive.OrdinaryMatrix

/-- A four-element orbit and a fixed index are impossible under the
conductor bound for a faithful order-four Fourier coefficient. -/
theorem no_four_orbit {m : DescentMatrix} (M : OrdinaryMatrix m)
    (fixed : ∀ σ, m.π σ 4 = 4)
    (full : ∀ i, i ≠ 4 → ∃ σ, m.π σ 0 = i)
    (bound : ∀ (σ : ℂ ≃ₐ[ℚ] ℂ), m.π σ (m.π σ 0) ≠ 0 →
      (m.x 0 - m.x (m.π σ (m.π σ 0)))^2 +
      (m.x (m.π σ 0) - m.x (m.π σ (m.π σ (m.π σ 0))))^2 ≤ 2 / 15) : False := by
  obtain ⟨σ,i,j,k,e0,ei,ej,hi,hj,hk,fi,fj,fk,sum,adj,opp⟩ := M.cyclic_data fixed full
  obtain ⟨n,hn,strong⟩ := M.fixed_parameters fixed full
  have hb := bound σ (by rw [e0,ei]; exact hj)
  rw [e0,ei,ej] at hb
  let a := fun t => M.root t * Real.sqrt (m.x 4)
  have sq (t : Fin 5) (ht : t ≠ 4) : a t ^ 2 = m.x t := by
    dsimp only [a]
    rw [mul_pow, Real.sq_sqrt (m.xpos 4).le]
    exact M.root_weight fixed full t ht
  have lower : (8/5)^2 * m.x 0 ≤ m.x 4 := by
    have h := M.dim_lower 4 (by decide)
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h 2)
      (m.xpos 0).le).trans_eq (M.dim_weight 4)
  refine quartic_bounds (a := a 0) (b := a i) (c := a j) (d := a k)
    (m.xpos 4) ?_ ?_ ?_ hn ?_ ?_ ?_ ?_ ?_ ?_
  · rw [sq 0 (by decide),sq i fi,sq j fj,sq k fk]
    exact sum
  · dsimp only [a]
    rw [← add_mul,← add_mul,mul_mul_mul_comm,← pow_two,Real.sq_sqrt (m.xpos 4).le,adj]
    ring
  · dsimp only [a]
    linear_combination (m.x 4) * opp +
      (2 * M.root 0 * M.root j + 2 * M.root i * M.root k) * Real.sq_sqrt (m.xpos 4).le
  · rw [sq 0 (by decide),sq i fi]
    exact m.xmin i hi
  · rw [sq 0 (by decide),sq j fj]
    exact m.xmin j hj
  · rw [sq 0 (by decide),sq k fk]
    exact m.xmin k hk
  · rw [sq 0 (by decide)]
    exact lower
  · intro one
    rw [sq 0 (by decide),sq i fi,sq k fk]
    exact ⟨strong one i hi,strong one k hk⟩
  · rw [sq 0 (by decide),sq i fi,sq j fj,sq k fk]
    exact hb

end CatLib.RankFive.OrdinaryMatrix
