/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 11:18:50 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TriangleSheets

/-! # Descent of the six-sheeted action through the sphere relations -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Sphere.Four.Triangle
open ArtinBraid BraidPadding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {G : Type*} [Group G] (x y : G)

local notation "S" => reflect (G := G)
local notation "U" => left x y
local notation "V" => right x y

def action : GroupOn 4 →* Equiv.Perm (Sheets G) :=
  ArtinBraid.lift (fun i => if i.val = 1 then V else U)
    (by
      intro i j h
      rw [ite_eq_right (by omega),ite_eq_right (by omega)])
    (by
      intro i j h
      by_cases hi : i.val = 1
      · rw [ite_eq_left hi,ite_eq_right (by omega),second_braid,first_braid]
      · rw [ite_eq_right hi,ite_eq_left (by omega),first_braid,second_braid])

theorem first_image : action x y a = U := by rw [action,lift_generator]; rfl
theorem middle_image : action x y b = V := by rw [action,lift_generator]; rfl
theorem third_image : action x y c = U := by rw [action,lift_generator]; rfl

theorem three_trivial : action x y (addStrand 3 (fullTwist 3)) = 1 := by
  simp only [fullTwist,around,map_one,mul_one,one_mul,map_mul,addStrand_generator]
  change action x y c * action x y c *
    (action x y b * (action x y c * action x y c) * action x y b) = 1
  rw [third_image,middle_image]
  calc
    _ = U * (U * V * U) * (U * V) := by simp only [mul_assoc]
    _ = 1 := by
      rw [first_braid,right]
      simp only [← mul_assoc]
      simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using cube x y

theorem four_trivial : action x y (fullTwist 4) = 1 := by
  rw [fullTwist,map_mul,three_trivial,one_mul]
  simp only [around,map_one,mul_one,map_mul,addStrand_generator]
  change action x y a * (action x y b * (action x y c * action x y c) * action x y b) *
    action x y a = 1
  rw [third_image,middle_image,first_image]
  calc
    _ = (U * V * U) * (U * V * U) := by simp only [mul_assoc]
    _ = 1 := by rw [first_braid,flip_flip]

section
variable {H : Type*} [Group H] {n : ℕ} {g : GroupOn n}

def OuterRelation : (k : ℕ) → (GroupOn k →* H) → Prop
  | 0, _ => True
  | k+1, φ => φ (addStrand k (fullTwist k)) = 1

theorem outer_criterion (h : OuterTwist g) (φ : GroupOn n →* H)
    (hf : φ (fullTwist n) = 1) (ho : OuterRelation n φ) : φ g = 1 := by
  induction h with
  | full => exact hf
  | complement => exact ho
  | conjugate _ _ ih => rw [map_mul,map_mul,map_inv,ih φ hf ho,mul_one,mul_inv_cancel]

def Periods (r : ℕ) : (k : ℕ) → (GroupOn k →* H) → Prop
  | 0, _ => True
  | k+1, φ => φ (fullTwist (k+1)) ^ r = 1 ∧ Periods r k (φ.comp (addStrand k))

theorem disk_criterion (h : DiskTwist g) (φ : GroupOn n →* H) {r : ℕ}
    (hp : Periods r n φ) : φ g ^ r = 1 := by
  induction h with
  | full n =>
    cases n with
    | zero => simp [fullTwist]
    | succ n => exact hp.1
  | add _ ih => exact ih _ hp.2
  | conjugate _ _ ih =>
    rw [map_mul,map_mul,map_inv,conj_pow,ih φ hp,mul_one,mul_inv_cancel]
end

theorem kill {g : GroupOn 4} (h : OuterTwist g) : action x y g = 1 :=
  outer_criterion h _ (four_trivial x y) (three_trivial x y)

theorem disk_power {r : ℕ} (hx : x^r = 1) (hy : y^r = 1) (hxy : (x*y)^r = 1)
    {g : GroupOn 4} (h : DiskTwist g) : action x y g ^ r = 1 := by
  apply disk_criterion h
  refine ⟨?_,?_,?_,?_,trivial⟩
  · rw [four_trivial,one_pow]
  · change action x y (addStrand 3 (fullTwist 3)) ^ r = 1
    rw [three_trivial,one_pow]
  swap
  · simp [fullTwist,around]
  simp only [MonoidHom.comp_apply,fullTwist,around,map_mul,map_one,mul_one,one_mul,addStrand_generator]
  change (action x y c * action x y c) ^ r = 1
  rw [third_image,← pow_two]
  exact pair_order x y hx hy hxy

end CatLib.Frobenius.Sphere.Four.Triangle
