/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.Topology.Simplex.Homeomorphism
public import CatLib.Topology.Homotopy.OpenBox

@[expose] public section

open Convexity
open scoped Convexity.StdSimplex

/-! # A boundary-preserving homeomorphism of the cube and the simplex -/

noncomputable section

open Set Metric Cube.Relative
open scoped unitInterval Topology Topology.Homotopy

namespace Convexity.StdSimplex

/-- The cube as the closed unit ball of the supremum norm. -/
def cubeBallHomeomorph (n : ℕ) : (I^(Fin n)) ≃ₜ closedBall (0 : Fin n → ℝ) 1 :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective
      (fun c => (⟨fun i => 2 * (c i : ℝ) - 1, mem_closedBall_zero_iff.2
        ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
          rw [Real.norm_eq_abs, abs_le]
          constructor <;> linarith [(c i).2.1, (c i).2.2])⟩ : closedBall (0 : Fin n → ℝ) 1))
      ⟨fun c d h => funext fun i => Subtype.ext (by
          have := congrFun (congrArg Subtype.val h) i
          simp only at this
          linarith),
        fun y => by
          have hy := fun i => abs_le.1 ((Real.norm_eq_abs _).symm.le.trans
            ((norm_le_pi_norm y.1 i).trans (mem_closedBall_zero_iff.1 y.2)))
          refine ⟨fun i => ⟨(y.1 i + 1) / 2, by linarith [(hy i).1], by linarith [(hy i).2]⟩, ?_⟩
          exact Subtype.ext (funext fun i => by change 2 * ((y.1 i + 1) / 2) - 1 = _; ring)⟩)
    (Continuous.subtype_mk (continuous_pi fun i => by fun_prop) _)

/-- The homeomorphism of the cube and the simplex. -/
def cubeHomeomorph (n : ℕ) : (I^(Fin n)) ≃ₜ StdSimplex ℝ (Fin (n + 1)) :=
  (cubeBallHomeomorph n).trans (toClosedBallHomeomorph n).symm

/-- It carries the boundary of the cube to the points with a vanishing coordinate. -/
theorem exists_cubeHomeomorph_eq_zero_iff (n : ℕ) (c : I^(Fin n)) :
    (∃ i, (cubeHomeomorph n c).1 i = 0) ↔ c ∈ Cube.boundary (Fin n) := by
  rw [← norm_toClosedBall_eq_one_iff]
  change ‖((toClosedBallHomeomorph n) ((toClosedBallHomeomorph n).symm _) : Fin n → ℝ)‖ = 1 ↔ _
  rw [Homeomorph.apply_symm_apply]
  change ‖fun i => 2 * (c i : ℝ) - 1‖ = 1 ↔ _
  have habs : ∀ i, ‖2 * (c i : ℝ) - 1‖ ≤ 1 := fun i => by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(c i).2.1, (c i).2.2]
  constructor
  · intro h
    by_contra hne
    simp only [Cube.boundary, mem_ofPred_eq, not_exists, not_or] at hne
    have : ‖fun i => 2 * (c i : ℝ) - 1‖ < 1 := (pi_norm_lt_iff zero_lt_one).2 fun i => by
      have h0 : (0 : ℝ) < c i := lt_of_le_of_ne (c i).2.1 fun e => (hne i).1 (Subtype.ext e.symm)
      have h1 : (c i : ℝ) < 1 := lt_of_le_of_ne (c i).2.2 fun e => (hne i).2 (Subtype.ext e)
      rw [Real.norm_eq_abs, abs_lt]
      constructor <;> linarith
    exact this.ne h
  · rintro ⟨i, hi⟩
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 habs) ?_
    refine le_trans ?_ (norm_le_pi_norm _ i)
    rcases hi with hi | hi <;> (simp [hi]; try norm_num)

end Convexity.StdSimplex
