/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 11:17:19 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FourMarks

/-! # A six-sheeted action for the four-point triangle group

To realize a prescribed pair of elements on the pure subgroup, let the
braid group permute six copies of the target. The two adjacent generators
are conjugate by a reflection and their product has order dividing three.
-/

@[expose] public section
namespace CatLib.Frobenius.Sphere.Four.Triangle
open ArtinBraid BraidPadding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {G : Type*} [Group G] (x y : G)

abbrev Sheets (G : Type*) := Bool × Fin 3 × G

def label : Fin 3 → G
  | 0 => x
  | 1 => y
  | 2 => (x*y)⁻¹

def reflect : Equiv.Perm (Sheets G) where
  toFun v := (!v.1,v.2)
  invFun v := (!v.1,v.2)
  left_inv := by rintro ⟨b,i,g⟩; simp
  right_inv := by rintro ⟨b,i,g⟩; simp

def left : Equiv.Perm (Sheets G) where
  toFun
    | (true,i,g) => (false,i+1,g)
    | (false,i,g) => (true,i-1,label x y i * g)
  invFun
    | (true,i,g) => (false,i+1,(label x y (i+1))⁻¹ * g)
    | (false,i,g) => (true,i-1,g)
  left_inv := by rintro ⟨_|_,i,g⟩ <;> simp
  right_inv := by rintro ⟨_|_,i,g⟩ <;> simp

local notation "S" => reflect (G := G)
local notation "U" => left x y

def right := S * U * S
local notation "V" => right x y

omit [Group G] in
theorem flip_flip : S * S = 1 := by
  apply Equiv.ext
  rintro ⟨_|_,i,g⟩ <;> rfl

theorem cube : (U * S)^3 = 1 := by
  apply Equiv.ext
  rw [pow_succ,pow_two]
  rintro ⟨_|_,i,g⟩
  · change (false,i+1+1+1,g) = (false,i,g)
    fin_cases i <;> rfl
  · change (true,i-1-1-1,label x y (i-1-1) * (label x y (i-1) * (label x y i * g))) =
      (true,i,g)
    fin_cases i
    · change (true,(0 : Fin 3),y * ((x*y)⁻¹ * (x*g))) = (true,0,g)
      simp [mul_assoc]
    · change (true,(1 : Fin 3),(x*y)⁻¹ * (x * (y*g))) = (true,1,g)
      simp [mul_assoc]
    · change (true,(2 : Fin 3),x * (y * ((x*y)⁻¹ * g))) = (true,2,g)
      simp [mul_assoc]

theorem first_braid : U * V * U = S := by
  apply mul_right_cancel (b := S)
  rw [flip_flip]
  simpa only [right,pow_succ,pow_zero,one_mul,mul_assoc] using cube x y

theorem second_braid : V * U * V = S := by
  have h := congrArg (fun g => S * g * S) (first_braid x y)
  simpa only [right,mul_assoc,← mul_assoc S S,flip_flip,one_mul] using h

theorem label_order {r : ℕ} (hx : x^r = 1) (hy : y^r = 1) (hxy : (x*y)^r = 1)
    (i : Fin 3) : label x y i ^ r = 1 := by
  fin_cases i
  · exact hx
  · exact hy
  · change ((x*y)⁻¹)^r = 1
    rw [inv_pow,hxy,inv_one]

theorem square_pos (i : Fin 3) (g : G) (r : ℕ) :
    ((U ^ 2)^r) (true,i,g) = (true,i,label x y (i+1)^r * g) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,ih,pow_succ' (label x y _) r,mul_assoc]
    change (true,i+1-1,label x y (i+1) * (label x y (i+1)^r * g)) = _
    rw [add_sub_cancel_right]

theorem square_neg (i : Fin 3) (g : G) (r : ℕ) :
    ((U ^ 2)^r) (false,i,g) = (false,i,label x y i ^r * g) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,ih,pow_succ' (label x y _) r,mul_assoc]
    change (false,i-1+1,label x y i * (label x y i^r * g)) = _
    rw [sub_add_cancel]

theorem pair_order {r : ℕ} (hx : x^r = 1) (hy : y^r = 1) (hxy : (x*y)^r = 1) :
    (U^2)^r = 1 := by
  apply Equiv.ext
  rintro ⟨_|_,i,g⟩
  · rw [square_neg,label_order _ _ hx hy hxy,one_mul]; rfl
  · rw [square_pos,label_order _ _ hx hy hxy,one_mul]; rfl

end CatLib.Frobenius.Sphere.Four.Triangle
