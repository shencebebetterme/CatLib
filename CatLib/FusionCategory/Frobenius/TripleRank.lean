/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:31:06 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrbitTriples
public import CatLib.FusionCategory.Frobenius.OrbitExcess

/-! # A rank bound proportional to the number of adjoint orbits -/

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

theorem three_in_piece {g : I} (motion : DyadicMotion (d g ^ 2)) (n : ℕ) (x : I) :
    3 ≤ (univ.filter (· ∈ piece C n x)).card := by
  obtain ⟨y,hy,z,hz,yx,zx,yz⟩ := orbit_triples motion n x
  have hx := (piece_eq_iff n x x).mp rfl
  exact two_lt_card_iff.mpr ⟨x,y,z,mem_filter.mpr ⟨mem_univ _,hx⟩,mem_filter.mpr ⟨mem_univ _,hy⟩,
    mem_filter.mpr ⟨mem_univ _,hz⟩,yx.ne.symm,zx.ne.symm,yz.ne⟩

theorem triple_rank {g : I} (motion : DyadicMotion (d g ^ 2)) (n : ℕ)
    (large : 4 ≤ (univ.filter (· ∈ piece C n (fusionUnitClass ℂ))).card) :
    3 * orbitCount C n + 1 ≤ Fintype.card I := by
  let P := piece C n
  let T := univ.image P
  have maps : (↑(univ : Finset I) : Set I).MapsTo P T := fun _ hi => mem_image_of_mem _ hi
  have eq (x : I) : univ.filter (fun i => P i = P x) = univ.filter (· ∈ piece C n x) := by
    ext i
    simp only [P,mem_filter,piece_eq_iff]
  change 3 * T.card < Fintype.card I
  rw [← card_univ,card_eq_sum_card_fiberwise maps,mul_comm,← smul_eq_mul,← sum_const]
  apply sum_lt_sum
  · intro S hS
    obtain ⟨x,_,rfl⟩ := mem_image.mp hS
    rw [eq]
    exact three_in_piece motion n x
  exact ⟨P (fusionUnitClass ℂ),mem_image_of_mem P (mem_univ _),by rw [eq]; exact large⟩

theorem rank_seven (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (large : ∀ n, 3 * orbitCount C n + 1 ≤ Fintype.card I) : 7 ≤ Fintype.card I := by
  obtain ⟨n,stable⟩ := exists_stable C
  have le := grading_le_orbits stable
  rw [two] at le
  have := large n
  omega

end CatLib.Frobenius.Tower
