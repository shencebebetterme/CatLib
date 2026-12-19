/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:08:15 +08:00
-/
module

public import CatLib.LinearAlgebra.RootedGraph.Recurrence
public import CatLib.LinearAlgebra.RootedGraph.SpectralBounds
public import CatLib.LinearAlgebra.RootedGraph.DeterminantBound

/-! # A uniform house bound for the tail invariant -/

@[expose] public section
noncomputable section
namespace CatLib.RootedGraph
open Finset Matrix CyclotomicMean
open scoped Classical
set_option maxHeartbeats 800000
universe u
variable (G : RootedGraph.{u})
set_option backward.isDefEq.respectTransparency false
theorem invariant_map (σ : Aut) (x : ℂ) : σ (G.invariant x) = G.invariant (σ x) := by
  simp only [invariant,map_sub,map_add,map_mul,map_pow,characteristic_map]

theorem invariant_integral {x : ℂ} (h : IsIntegral ℤ x) : IsIntegral ℤ (G.invariant x) := by
  have d := G.characteristic_integral h
  have e := G.grow.characteristic_integral h
  exact ((d.pow 2).add (e.pow 2)).sub ((h.mul d).mul e)

theorem initial_bound {B : ℕ} (two : 2 ≤ (B:ℝ)) (rows : ∀ i, G.sizeAt i ≤ B)
    {x : ℂ} (hx : ‖x‖ ≤ B) :
    ‖G.characteristic x‖ ≤ detCap (Fintype.card G.V) B ∧
    ‖G.grow.characteristic x‖ ≤ detCap (Fintype.card G.V) B := by
  have one : 1 ≤ B := by exact_mod_cast (show (1:ℝ) ≤ B by linarith)
  refine ⟨G.detCap_bound one hx (G.tail_rows two rows 0) (Nat.le_succ _),?_⟩
  have r := G.tail_rows two rows 1
  have e := G.tail_size 1
  rw [tail_succ] at r e
  exact G.grow.detCap_bound one hx r e.le

def invariantCap (s B : ℕ) := (B+2) * (detCap s B)^2

theorem invariant_bound {B : ℕ} (two : 2 ≤ (B:ℝ)) (rows : ∀ i, G.sizeAt i ≤ B)
    {x : ℂ} (hx : ‖x‖ ≤ B) :
    ‖G.invariant x‖ ≤ invariantCap (Fintype.card G.V) B := by
  let D := detCap (Fintype.card G.V) B
  obtain ⟨a,b⟩ := G.initial_bound two rows hx
  unfold invariant
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_pow,norm_pow,norm_mul,norm_mul]
  calc
    _ ≤ (D:ℝ)^2 + (D:ℝ)^2 + B * (D:ℝ) * (D:ℝ) := by gcongr
    _ = _ := by unfold invariantCap; push_cast; dsimp [D]; ring

theorem invariant_lower {B : ℕ} (two : 2 ≤ (B:ℝ)) (rows : ∀ i, G.sizeAt i ≤ B)
    (n : ℕ) {d : ℕ} (deg : (orbit ((G.tail (n+1)).perron.r : ℂ)).card ≤ d) :
    1 ≤ ‖G.invariant (G.tail (n+1)).perron.r‖ *
      ((invariantCap (Fintype.card G.V) B ^ d : ℕ) : ℝ) := by
  let T := G.tail (n+1)
  have last := (T.characteristic_zero _).mpr T.perron_mem
  have nz : G.invariant T.perron.r ≠ 0 := by
    rw [G.invariant_end n last]
    exact pow_ne_zero _ ((G.tail n).characteristic_ne _ (G.strictMono (Nat.lt_succ_self n)))
  have hb : 0 < B := by exact_mod_cast (show 0 < (B:ℝ) by linarith)
  have one : 1 ≤ (invariantCap (Fintype.card G.V) B : ℝ) := by
    have pos : 0 < invariantCap (Fintype.card G.V) B := by
      unfold invariantCap detCap
      have fac := Nat.factorial_pos (Fintype.card G.V + 1)
      positivity
    exact_mod_cast Nat.succ_le_of_lt pos
  rw [Nat.cast_pow]
  exact norm_lower T.perron_integral G.invariant G.invariant_map (G.invariant_integral T.perron_integral)
    nz one (fun σ => G.invariant_bound two rows (T.perron_house (G.tail_rows two rows _) σ)) deg
end CatLib.RootedGraph
