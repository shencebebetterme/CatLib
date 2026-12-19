/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:11:55 +08:00
-/
module

public import CatLib.NumberTheory.SmallHouse.Negative
public import CatLib.FusionCategory.Dimension.GraphIndex

/-! # The two possible small indices from cyclotomicity and total positivity -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory CyclotomicMean
open scoped Classical
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
/-- Arithmetic form of Calegari–Morrison–Snyder, Theorem 1.0.8.
We include the upper endpoint. -/
theorem CyclotomicMean.small_index {a : ℝ} (cyclo : IsCyclotomicInteger (a:ℂ))
    (pos : ∀ σ : Aut, ∃ t : ℝ, 0 ≤ t ∧ t ≤ a ∧ σ (a:ℂ) = (t:ℂ))
    (lo : 4 < a) (hi : a ≤ 4 + 10/33) :
    a = 3 + 2 * Real.cos (2*Real.pi/7) ∨ a = (5+Real.sqrt 13)/2 := by
  have c : IsCyclotomicInteger ((a-2:ℝ):ℂ) := by
    obtain ⟨n,z,hn,hz,h⟩ := cyclo
    refine ⟨n,z,hn,hz,?_⟩
    rw [Complex.ofReal_sub,Complex.ofReal_ofNat]
    exact sub_mem h (by norm_num)
  have images (σ : Aut) : ∃ t : ℝ, -2 ≤ t ∧ t ≤ a-2 ∧ σ ((a-2:ℝ):ℂ) = (t:ℂ) := by
    obtain ⟨t,p,b,e⟩ := pos σ
    exact ⟨t-2,by linarith,by linarith,by simp [map_ofNat,e]⟩
  have max (σ : Aut) : ‖σ ((a-2:ℝ):ℂ)‖ ≤ a-2 := by
    obtain ⟨t,p,b,e⟩ := images σ
    rw [e,Complex.norm_real,Real.norm_eq_abs,abs_le]
    exact ⟨by linarith,b⟩
  have h := classification c max (by linarith) (by linarith)
  rcases h with rad|cos
  · by_cases r : a-2 = (1+Real.sqrt 13)/2
    · right; linarith
    have three : a-2 = (Real.sqrt 7 + Real.sqrt 3)/2 ∨ a-2 = Real.sqrt 5 ∨
        a-2 = Real.sqrt (3+Real.sqrt 5) := by unfold RadicalValue at rad; tauto
    obtain ⟨σ,neg⟩ := negative_small (isCyclotomicInteger_iff_integral_and_field.mp c).1 (by linarith) (by linarith) three
    obtain ⟨t,p,_,e⟩ := images σ
    have eq : t = -(a-2) := by exact_mod_cast e.symm.trans neg
    linarith
  left; linarith

/-- A principal graph and a realization of its index as an FP dimension
supply exactly the arithmetic hypotheses. -/
theorem FusionCategory.small_graph_index (G : RootedGraph)
    (k : Type) [Field k] [IsAlgClosed k] [CharZero k] {C : Type*}
    [Category.{0} C] [FusionCategory k C] (X : C)
    (eq : (fusionFPDim k X : ℂ) = G.index) (lo : 4 < fusionFPDim k X)
    (hi : fusionFPDim k X ≤ 4 + 10/33) :
    fusionFPDim k X = 3 + 2 * Real.cos (2*Real.pi/7) ∨
      fusionFPDim k X = (5+Real.sqrt 13)/2 := by
  apply small_index (FusionCategory.fp_cyclotomic k X) _ lo hi
  intro σ
  obtain ⟨t,_,_,_,image,norm⟩ :=
    SpectralOutliers.conjugate_square G.nat G.symm G.perron_ne G.perron.eigen σ
  have b := FusionCategory.fp_house k X σ
  rw [eq,RootedGraph.index,norm] at b
  exact ⟨t^2,sq_nonneg _,b,by rw [eq,RootedGraph.index,← image,Complex.ofReal_pow]⟩
end CatLib
