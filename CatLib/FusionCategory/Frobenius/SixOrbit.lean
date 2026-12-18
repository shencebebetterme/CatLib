/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:28:24 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrbitSpan
public import CatLib.FusionCategory.Frobenius.FibonacciReduction

/-! # At least six rationally independent dimensions on every orbit -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter BalancedCover Finset Module DeligneExchange
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "d" => IntrinsicSphericalization.simpleDimension C
local notation "φ" => (fusionFPDim ℂ Fibonacci.tauLine : ℂ)

theorem six_in_span {g : I} (motion : DyadicMotion (d g ^ 2))
    (path : Persistent (φ^2) g) (sd : Nonempty (g.rep ≅ g.repᘁ)) (n : ℕ) (x : I) :
    6 ≤ finrank ℚ (orbitSpan n x) := by
  obtain ⟨σ,moved⟩ := moving_actor_powers motion
  obtain ⟨a,ha,move⟩ := moved n 3
  obtain ⟨b,hb,eq⟩ := path.stage sd n
  obtain ⟨ρ,other⟩ := tau_moved
  apply six_of_stable_span _ _ _ (orbitSpan_stable x ha) (orbitSpan_stable x hb) (σ^4) ρ
  · rw [← pow_mul]; exact move
  · have sq : (σ^2) (d b) ^ 2 = d b ^ 2 := by rw [← map_pow,eq,tau_fixed]
    rw [show (4:ℕ) = 2*2 from rfl,pow_mul,pow_two (σ^2),AlgEquiv.mul_apply]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with e|e
    · rw [e,e]
    rw [e,map_neg,e,neg_neg]
  intro e
  exact other (by rw [← eq,map_pow,e])

theorem six_rank (large : ∀ n x, 6 ≤ finrank ℚ (orbitSpan (C := C) n x)) (n : ℕ) :
    6 * orbitCount C n ≤ Fintype.card I := by
  let P := piece C n
  let T := univ.image P
  have maps : (↑(univ : Finset I) : Set I).MapsTo P T := fun _ hi => mem_image_of_mem _ hi
  change 6 * T.card ≤ Fintype.card I
  rw [← card_univ,card_eq_sum_card_fiberwise maps,mul_comm,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro S hS
  obtain ⟨x,_,rfl⟩ := mem_image.mp hS
  simp only [P,piece_eq_iff]
  exact (large n x).trans (span_le_piece n x)

theorem rank_twelve (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (bound : ∀ n, 6 * orbitCount C n ≤ Fintype.card I) : 12 ≤ Fintype.card I := by
  obtain ⟨n,stable⟩ := exists_stable C
  have le := grading_le_orbits stable
  rw [two] at le
  have := bound n
  omega

end CatLib.Frobenius.Tower
