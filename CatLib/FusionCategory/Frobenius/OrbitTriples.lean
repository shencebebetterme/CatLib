/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:30:22 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrbitRatios

/-! # Three rationally inequivalent intrinsic squared norms through every label -/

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

def normSeparated (i j : I) : Prop :=
  ∀ q : ℚ, squaredNormOfIso ℂ (simpleDoubleDualIso ℂ i) /
    squaredNormOfIso ℂ (simpleDoubleDualIso ℂ j) ≠ q

theorem normSeparated.ne {i j : I} (h : normSeparated i j) : i ≠ j := by
  rintro rfl
  apply h 1
  rw [norm_eq C,div_self (pow_ne_zero _ ((signed_weights C).nonzero i)),Rat.cast_one]

private theorem separated_of_ratio (σ : ℂ ≃ₐ[ℚ] ℂ) (i j : I)
    (h : (σ ^ 2) (d i) / d i ≠ (σ ^ 2) (d j) / d j) : normSeparated i j := by
  intro q eq
  rw [norm_eq C,norm_eq C,← div_pow] at eq
  have sq : σ (d i / d j) ^ 2 = (d i / d j)^2 := by
    rw [← map_pow,eq,map_ratCast]
  have fix : (σ^2) (d i / d j) = d i / d j := by
    rw [pow_two,AlgEquiv.mul_apply]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with e|e
    · rw [e,e]
    rw [e,map_neg,e,neg_neg]
  have ni := (signed_weights C).nonzero i
  have nj := (signed_weights C).nonzero j
  rw [map_div₀,div_eq_div_iff ((map_ne_zero _).mpr nj) nj] at fix
  apply h
  rw [div_eq_div_iff ni nj,fix,mul_comm]

theorem orbit_triples {g : I} (motion : DyadicMotion (d g ^ 2)) (n : ℕ) (x : I) :
    ∃ y ∈ piece C n x, ∃ z ∈ piece C n x,
      normSeparated y x ∧ normSeparated z x ∧ normSeparated y z := by
  obtain ⟨σ,moved⟩ := moving_actor motion
  obtain ⟨a,ha,move⟩ := moved n
  let S := univ.filter (· ∈ piece C n x)
  have hx : x ∈ S := mem_filter.mpr ⟨mem_univ _,
    self_mem (B) (fusionBasedRingData_isFusion ℂ).2 (closed_stage (B) n) x⟩
  let X : S := ⟨x,hx⟩
  let : Nonempty S := ⟨X⟩
  let M (i j : S) := signedCoefficient C a i.val j.val
  let v (i : S) := d i.val
  have row (i : S) : ∑ j, (M i j : ℂ) * v j = d a * v i := by
    rw [show d a * v i = _ from ((signed_weights C).row a i.val).symm]
    let F (j : I) := (signedCoefficient C a i.val j : ℂ) * d j
    refine (sum_subtype S (by simp : ∀ j, j ∈ S ↔ j ∈ S) F).symm.trans
      (sum_subset (subset_univ S) ?_)
    intro j _ hj
    have z : (signedCoefficient C a i.val j : ℂ) = 0 := by
      by_contra ne
      apply hj
      exact mem_filter.mpr ⟨mem_univ _,trans (B) (closed_stage (B) n) (mem_filter.mp i.property).2
        ⟨a,ha,(signed_weights C).support a i.val j ne⟩⟩
    simp [F,z]
  let r (i : S) := (σ ^ 2) (v i) / v i
  let T := univ.image r
  have three : 3 ≤ T.card := three_ratios v (fun i => (signed_weights C).nonzero i.val)
    M (d a) row (σ ^ 2) move
  have two : 1 < (T.erase (r X)).card := by
    rw [card_erase_of_mem (mem_image_of_mem r (mem_univ X))]
    unfold T at three
    omega
  obtain ⟨u,hu,w,hw,ne⟩ := one_lt_card.mp two
  obtain ⟨ux,hu⟩ := mem_erase.mp hu
  obtain ⟨wx,hw⟩ := mem_erase.mp hw
  obtain ⟨y,_,rfl⟩ := mem_image.mp hu
  obtain ⟨z,_,rfl⟩ := mem_image.mp hw
  exact ⟨y.val,(mem_filter.mp y.property).2,z.val,(mem_filter.mp z.property).2,
    separated_of_ratio σ _ _ ux,separated_of_ratio σ _ _ wx,separated_of_ratio σ _ _ ne⟩

end CatLib.Frobenius.Tower
