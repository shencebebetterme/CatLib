/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:28:19 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CubicMotion
public import CatLib.FusionCategory.Frobenius.IntrinsicOrbit

/-! # Galois motion descends the adjoint tower

Fixing every signed dimension in an adjoint stage fixes the squares
of all signed dimensions one stage earlier. The possible changes of
sign disappear upon squaring the automorphism.
-/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter BalancedCover IntrinsicSphericalization Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "d" => IntrinsicSphericalization.simpleDimension C

private theorem fixed_previous (n : ℕ) (σ : ℂ ≃ₐ[ℚ] ℂ)
    (fixed : ∀ a ∈ (B).upperCentralSeries (n+1), σ (d a) = d a)
    (i : I) (hi : i ∈ (B).upperCentralSeries n) : (σ ^ 2) (d i) = d i := by
  have sq : σ (d i ^ 2) = d i ^ 2 := by
    have row := (signed_weights C).row i (fusionDualClass ℂ i)
    rw [simpleDimension_dual,← pow_two] at row
    rw [← row,map_sum]
    apply sum_congr rfl
    intro j _
    by_cases z : (signedCoefficient C i (fusionDualClass ℂ i) j : ℂ) = 0
    · simp [z]
    have mem : j ∈ (B).upperCentralSeries (n+1) :=
      BasedRingData.Generated.of_mem ⟨i,hi,(signed_weights C).support _ _ _ z⟩
    rw [map_mul,map_intCast,fixed j mem]
  rw [map_pow] at sq
  rw [pow_two,AlgEquiv.mul_apply]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with h|h
  · rw [h,h]
  rw [h,map_neg,h,neg_neg]

theorem moving_actor_powers {x : I} (motion : DyadicMotion (d x ^ 2)) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, ∀ n k : ℕ, ∃ a ∈ (B).upperCentralSeries n,
      (σ ^ (2 ^ k : ℕ)) (d a) ≠ d a := by
  obtain ⟨σ,hσ⟩ := motion
  refine ⟨σ,fun n k => ?_⟩
  induction n generalizing k with
  | zero =>
    refine ⟨x,Set.mem_univ _,fun h => hσ k ?_⟩
    rw [map_pow,h]
  | succ n ih =>
    by_contra! fixed
    obtain ⟨a,ha,out⟩ := ih (k+1)
    rw [pow_succ,pow_mul] at out
    exact out (fixed_previous n _ fixed a ha)

/-- One automorphism works at all stages. At each stage its fourth power
moves the dimension of at least one acting label. -/
theorem moving_actor {x : I} (motion : DyadicMotion (d x ^ 2)) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, ∀ n, ∃ a ∈ (B).upperCentralSeries n, ((σ ^ 2) ^ 2) (d a) ≠ d a := by
  obtain ⟨σ,descend⟩ := moving_actor_powers motion
  exact ⟨σ,fun n => by rw [← pow_mul]; exact descend n 2⟩

end CatLib.Frobenius.Tower
