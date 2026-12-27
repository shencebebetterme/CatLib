/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:21:50 +08:00
-/
module

public import CatLib.BraidGroup.BurauRestriction
public import CatLib.Models.SlTwo.DiskTwists

/-! # Infinite projective image of Burau actions at roots of unity
-/

@[expose] public section
noncomputable section
namespace CatLib.ArtinBraid.Burau
open Matrix SlTwo.DiskTwists

variable (a : ℂˣ)

theorem square_zero_on_three :
    (projective (a^2) 3).OnBlock (LinearMap.id : (Fin 2 → ℂ) →ₗ[ℂ] _)
      (generator 3 0 ^ 2) (neck a) := by
  refine ⟨1, fun x => ?_⟩
  change action (a^2) 3 _ x = (1 : ℂ) • (neck a *ᵥ x)
  rw [one_smul, map_pow, action_generator, sq]
  change step (a^2) (0 : Fin 2) (step (a^2) 0 x) = _
  ext i
  fin_cases i <;> norm_num [step_apply, changeVector, neck, mulVec, dotProduct, Fin.sum_univ_two] <;>
    ring

theorem square_one_on_three :
    (projective (a^2) 3).OnBlock (LinearMap.id : (Fin 2 → ℂ) →ₗ[ℂ] _)
      (generator 3 1 ^ 2) (bridge a) := by
  refine ⟨1, fun x => ?_⟩
  change action (a^2) 3 _ x = (1 : ℂ) • (bridge a *ᵥ x)
  rw [one_smul, map_pow, action_generator, sq]
  change step (a^2) (1 : Fin 2) (step (a^2) 1 x) = _
  ext i
  fin_cases i <;> norm_num [step_apply, changeVector, bridge, mulVec, dotProduct, Fin.sum_univ_two] <;>
    ring

/-- The first two coordinates are preserved by the two disk twists on four strands. -/
def firstTwo : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) where
  toFun x := ![x 0,x 1,0]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp

theorem firstTwo_injective : Function.Injective firstTwo := by
  intro x y h
  ext i
  fin_cases i
  · exact congrFun h 0
  · exact congrFun h 1

theorem square_zero_on_four :
    (projective (a^2) 4).OnBlock firstTwo (generator 4 0 ^ 2) (neck a) := by
  refine ⟨1, fun x => ?_⟩
  change action (a^2) 4 _ (firstTwo x) = (1 : ℂ) • firstTwo (neck a *ᵥ x)
  rw [one_smul, map_pow, action_generator, sq]
  change step (a^2) (0 : Fin 3) (step (a^2) 0 (firstTwo x)) = _
  ext i
  fin_cases i <;> norm_num [step_apply, changeVector, firstTwo, neck, mulVec, dotProduct,
    Fin.sum_univ_two] <;> ring

theorem full_twist_on_four :
    (projective (a^2) 4).OnBlock firstTwo ((generator 4 1 * generator 4 2) ^ 3) (triple a) := by
  refine ⟨(-a ^ 3)⁻¹, fun x => ?_⟩
  change action (a^2) 4 _ (firstTwo x) = (((-a ^ 3)⁻¹ : ℂˣ) : ℂ) • firstTwo (triple a *ᵥ x)
  rw [map_pow, map_mul, action_generator, action_generator, pow_succ, sq]
  let f := step (a^2) (1 : Fin 3) * step (a^2) (2 : Fin 3)
  change f (f (f (firstTwo x))) = _
  ext i
  fin_cases i <;> norm_num [f, Module.End.mul_apply, step_apply, changeVector, firstTwo, triple,
    mulVec, dotProduct, Fin.sum_univ_two] <;> field_simp [a.ne_zero] <;> ring

theorem infinite_order_three {r : ℕ} (h5 : 5 ≤ r) (h6 : r ≠ 6) (h10 : r ≠ 10)
    (hζ : IsPrimitiveRoot ((a:ℂ)^4) r) :
    ¬IsOfFinOrder ((projective (a^2) 3).conjugation (projective (a^2) 3)
      (generator 3 0 ^ 2 * (generator 3 1 ^ 2)⁻¹)) := by
  have he := (square_one_on_three a).inv Function.injective_id
  rw [Matrix.inv_eq_right_inv (bridge_mul_inv a.ne_zero)] at he
  exact ((square_zero_on_three a).mul he).infinite_order Function.injective_id
    (neck_bridge_pow_ne h5 h6 h10 hζ)

theorem infinite_order_four (hζ : IsPrimitiveRoot ((a:ℂ)^4) 10) :
    ¬IsOfFinOrder ((projective (a^2) 4).conjugation (projective (a^2) 4)
      (generator 4 0 ^ 2 * ((generator 4 1 * generator 4 2) ^ 3)⁻¹)) := by
  have he := (full_twist_on_four a).inv firstTwo_injective
  rw [Matrix.inv_eq_right_inv (triple_mul_inv a.ne_zero)] at he
  exact ((square_zero_on_four a).mul he).infinite_order firstTwo_injective (neck_triple_pow_ne hζ)

/-- Infinite projective image of the reduced Burau action at a root of unity
of order at least five other than six. Three strands suffice except at order
ten, where we use the three-strand twist inside the four-strand group. -/
theorem exists_infinite_order {n r : ℕ} (h5 : 5 ≤ r) (h6 : r ≠ 6)
    (hζ : IsPrimitiveRoot ((a:ℂ)^4) r) (hn : 3 ≤ n) (ht : r = 10 → 4 ≤ n) :
    ∃ g, ¬ IsOfFinOrder ((projective (a^2) n).conjugation (projective (a^2) n) g) := by
  by_cases h10 : r = 10
  · subst r
    exact exists_infinite_order_mono _ (ht rfl) ⟨_,infinite_order_four a hζ⟩
  · exact exists_infinite_order_mono _ hn ⟨_,infinite_order_three a h5 h6 h10 hζ⟩

/-- A choice of fourth root is unnecessary in the final image criterion. -/
theorem infinite_image_of_parameter (v : ℂˣ) {n r : ℕ} (h5 : 5 ≤ r) (h6 : r ≠ 6)
    (hζ : IsPrimitiveRoot ((v:ℂ)^2) r) (hn : 3 ≤ n) (ht : r = 10 → 4 ≤ n) :
    (Set.range ((projective v n).conjugation (projective v n))).Infinite := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (v:ℂ) (show 0 < 2 by decide)
  have hne : z ≠ 0 := by rintro rfl; simp [v.ne_zero.symm] at hz
  let a := Units.mk0 z hne
  have he : a ^ 2 = v := Units.ext (by simpa [a] using hz)
  have hs : IsPrimitiveRoot ((a:ℂ)^4) r := by
    rw [show 4 = 2*2 by decide, pow_mul, ← Units.val_pow_eq_pow_val, he]
    exact hζ
  rw [← he]
  obtain ⟨g,hg⟩ := exists_infinite_order a h5 h6 hs hn ht
  exact ProjectiveRep.infinite_image_of_infinite_order _ g hg

end CatLib.ArtinBraid.Burau
