/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:08:54 +08:00
-/
module

public import CatLib.LinearAlgebra.RootedGraph.SmallTail
public import CatLib.LinearAlgebra.RootedGraph.Invariant
public import CatLib.LinearAlgebra.RootedGraph.LengthEstimate
public import CatLib.NumberTheory.CyclotomicOutliers.DegreeBound

/-! # Effective nonabelianity after extending a rooted graph by a path -/

@[expose] public section
noncomputable section
namespace CatLib.RootedGraph
open Finset Matrix CyclotomicMean
open scoped Classical
set_option maxHeartbeats 800000
universe u
variable (G : RootedGraph.{u})
set_option backward.isDefEq.respectTransparency false
open IntermediateField
open scoped IntermediateField

/-- Degree bound for the radius, from the square with at most 2s outliers. -/
def radiusCap (s B : ℕ) := 2 * degreeCap (B^2) (2*s) (gapDenom s B)

theorem radius_degree {B n : ℕ} (two : 2 ≤ (B:ℝ)) (rows : ∀ i, G.sizeAt i ≤ B)
    (gap : 2 + 1/(gapDenom (Fintype.card G.V) B:ℝ) ≤ (G.tail n).perron.r)
    (cyclo : IsCyclotomicInteger (G.tail n).index) :
    (orbit ((G.tail n).perron.r : ℂ)).card ≤ radiusCap (Fintype.card G.V) B := by
  let T := G.tail n
  let q := gapDenom (Fintype.card G.V) B
  have hq : 0 < q := by unfold q gapDenom; positivity
  have house (σ : Aut) : ‖σ T.index‖ ≤ ((B^2:ℕ):ℝ) := by
    rw [index,map_pow,norm_pow,Nat.cast_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (T.perron_house (G.tail_rows two rows n) σ) 2
  have sq : 4 + 1/(q:ℝ) ≤ ‖T.index‖ := by
    rw [index,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    change 2 + 1/(q:ℝ) ≤ T.perron.r at gap
    nlinarith [sq_nonneg (T.perron.r-2),show 0 < 1/(q:ℝ) by positivity]
  exact (orbit_sq_le T.perron_integral).trans (Nat.mul_le_mul_left _
    (degree_bound cyclo house (G.few_outliers n) hq sq))

/-- Computable in the base vertex count s and a bound B ≥ 2 on the row
sums with the first added edge counted at the tip. Counts added edges. -/
def tailCutoff (s B : ℕ) : ℕ :=
  max 6 ((detCap s B)^2 * (invariantCap s B)^(radiusCap s B) * gapDenom s B + 2)

theorem noncyclotomic_from {B n : ℕ} (two : 2 ≤ (B:ℝ)) (rows : ∀ i, G.sizeAt i ≤ B)
    (ad : ¬ IsAD G) (hn : tailCutoff (Fintype.card G.V) B ≤ n) :
    ¬ IsCyclotomicInteger (G.tail n).index := by
  obtain ⟨six,big⟩ := max_le_iff.mp hn
  cases n with
  | zero => exact (by omega : False).elim
  | succ n =>
    intro cyclo
    let T := G.tail (n+1)
    let q := gapDenom (Fintype.card G.V) B
    have gap := G.tail_gap two rows ad six
    have deg := G.radius_degree two rows gap cyclo
    have hq : 0 < q := by unfold q gapDenom; positivity
    have ge : 2 + 1/(q:ℝ) ≤ ‖(T.perron.r:ℂ)‖ := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg T.perron.nonneg]
      exact gap
    have bd : ‖(T.perron.r:ℂ)‖ ≤ B := T.perron_house (G.tail_rows two rows _) (AlgEquiv.refl)
    have len := G.length_estimate hq ge ((T.characteristic_zero _).mpr T.perron_mem)
      (G.initial_bound two rows bd).1 (G.invariant_lower two rows n deg)
    exact (Nat.not_succ_le_self n) ((Nat.succ_le_succ len).trans (Nat.le_of_succ_le_succ big))

/-- Calegari–Morrison–Snyder, Theorem 1.0.6 with an explicit cutoff. -/
theorem effective_alternative {B n : ℕ} (two : 2 ≤ (B:ℝ)) (rows : ∀ i, G.sizeAt i ≤ B)
    (hn : tailCutoff (Fintype.card G.V) B ≤ n) :
    let T := G.tail n
    (IsAD T ∧ ∀ z ∈ spectrum ℂ (T.adj.map Complex.ofReal),
      ∃ q : ℂ, IsOfFinOrder q ∧ z = q + q⁻¹) ∨
    (2 < T.perron.r ∧ ¬ IsAbelianGalois ℚ ℚ⟮T.index⟯) := by
  by_cases ad : IsAD G
  · obtain ⟨h,le⟩ := G.small_tail ad n
    exact .inl ⟨h,(G.tail n).small le⟩
  have six := (max_le_iff.mp hn).1
  exact .inr ⟨(G.supercritical ad).trans_le (G.strictMono.monotone six),
    fun e => G.noncyclotomic_from two rows ad hn ((G.tail n).cyclotomic_iff.mpr e)⟩
end CatLib.RootedGraph
