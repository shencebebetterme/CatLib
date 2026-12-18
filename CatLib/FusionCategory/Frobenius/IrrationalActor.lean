/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:19:23 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrbitPerron
public import CatLib.FusionCategory.Frobenius.OrbitStabilizer
public import CatLib.FusionCategory.Dimension.WeakIntegralityIndex
public import Mathlib.NumberTheory.Real.Irrational

/-! # Irrational ratios on every orbit of every adjoint stage -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower.Perron
open CategoryTheory MonoidalCategory Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ

theorem fp_weights : Weights (B) f N where
  nonzero i := (pos i).ne'
  support a i j := (occurs a i j).mpr
  row := row
  col := col

theorem irrational_mass (nw : ¬ IsWeaklyIntegralFusion (C := C) ℂ) (n : ℕ) (x : I) :
    Irrational (mass f (piece C n x)) := by
  rintro ⟨q,hq⟩
  apply nw
  apply (rational_globalFPDim_iff_over ℂ).mp
  refine ⟨(orbitIndex (B) x n : ℚ) * q,?_⟩
  rw [Rat.cast_mul,Rat.cast_natCast,hq,fusionGlobalFPDim_numbering ℂ (Equiv.refl I)]
  exact index_mass (fusionBasedRingData_isFusion ℂ).2 fp_weights x n

/-- There is one actor for the whole stage. Its fusion with any simple
has a constituent of irrational dimension ratio to the input. -/
theorem irrational_actor (nw : ¬ IsWeaklyIntegralFusion (C := C) ℂ) (n : ℕ) :
    ∃ a ∈ (B).upperCentralSeries n, Irrational (f a ^ 2) ∧
      ∀ x : I, ∃ y ∈ piece C n x, (B).Occurs a x y ∧ Irrational (f y / f x) := by
  have irr := irrational_mass nw n (fusionUnitClass ℂ)
  rw [unit_piece,mass] at irr
  have actor : ∃ a ∈ (B).upperCentralSeries n, Irrational (f a ^ 2) := by
    by_contra! all
    apply irr
    have choose (a : I) : ∃ q : ℚ, a ∈ (B).upperCentralSeries n → (q : ℝ) = f a ^ 2 := by
      by_cases ha : a ∈ (B).upperCentralSeries n
      · obtain ⟨q,hq⟩ := not_not.mp (all a ha)
        exact ⟨q,fun _ => hq⟩
      exact ⟨0,fun h => (ha h).elim⟩
    choose q hq using choose
    exact ⟨∑ a ∈ univ.filter (· ∈ (B).upperCentralSeries n), q a,
      by rw [Rat.cast_sum]; exact sum_congr rfl fun a ha => hq a (mem_filter.mp ha).2⟩
  obtain ⟨a,ha,irr⟩ := actor
  refine ⟨a,ha,irr,?_⟩
  intro x
  by_contra! all
  have choose (y : I) : ∃ q : ℚ, (q : ℝ) = N a x y * f y / f x := by
    by_cases occ : (B).Occurs a x y
    · obtain ⟨q,hq⟩ := not_not.mp (all y ⟨a,ha,occ⟩ occ)
      refine ⟨(fusionMultiplicity ℂ a.rep x.rep y.rep : ℚ) * q,?_⟩
      rw [Rat.cast_mul,Rat.cast_natCast,hq,mul_div_assoc]
      rfl
    rw [not_ne_iff.mp (mt (occurs _ _ _).mpr occ),zero_mul,zero_div]
    exact ⟨0,by simp⟩
  choose q hq using choose
  apply irr
  refine ⟨(∑ y, q y)^2,?_⟩
  simp only [Rat.cast_pow,Rat.cast_sum,hq,← sum_div,row,mul_div_cancel_right₀ _ (pos x).ne']

end CatLib.Frobenius.Tower.Perron
