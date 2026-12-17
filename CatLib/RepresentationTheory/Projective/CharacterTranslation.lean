/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:58:51 +08:00
-/
module

public import CatLib.GroupTheory.MinimalConjugation
public import CatLib.RepresentationTheory.Projective.CommutatorCharacter

/-! # The action on projective characters of a normal subgroup

Transport a scalar projective character along conjugation, with the
correction factor supplied by the multiplier. The ratio of the resulting
character to the original one is an ordinary character. It gives the
translation part of the affine action on the character group.
-/

@[expose] public section
namespace CatLib.ProjectiveRep

open Subgroup

variable {G k : Type*} [Group G] [Field k] {ψ : G → G → kˣ}
  {A : Subgroup G} [A.Normal]

/-- The factor comparing projective operators at `g * a` and
`(g * a * g⁻¹) * g`. -/
def conjugationFactor (ψ : G → G → kˣ) (g : G) (a : A) : kˣ :=
  ψ g a / ψ (MulAut.conjNormal g a) g

theorem conjugation_push (g : G) (a : A) :
    (MulAut.conjNormal g a : G) * g = g * a := by
  rw [MulAut.conjNormal_apply, inv_mul_cancel_right]

variable (X : ProjectiveRep ψ) [Nontrivial X.V]
include X

/-- Projective conjugation intertwines the multipliers before and after
conjugation. -/
theorem conjugationFactor_prod (g : G) (a b : A) :
    conjugationFactor ψ g a * conjugationFactor ψ g b *
        ψ (MulAut.conjNormal g a) (MulAut.conjNormal g b) =
      ψ a b * conjugationFactor ψ g (a*b) := by
  let x : G := MulAut.conjNormal g a
  let y : G := MulAut.conjNormal g b
  have ex : x * g = g * a := conjugation_push _ _
  have ey : y * g = g * b := conjugation_push _ _
  unfold conjugationFactor
  rw [map_mul, coe_mul, coe_mul, div_mul_div_comm, div_mul_eq_mul_div,
    mul_div_assoc', div_eq_div_iff_mul_eq_mul]
  change ψ g a * ψ g b * ψ x y * ψ (x*y) g =
    ψ a b * ψ g (a*b) * (ψ x g * ψ y g)
  calc
    _ = ψ g a * ψ g b * (ψ x y * ψ (x*y) g) := by ac_rfl
    _ = ψ g a * ψ y g * (ψ g b * ψ x (g*b)) := by
      rw [X.multiplier_assoc, ey]; ac_rfl
    _ = ψ x g * ψ y g * (ψ g a * ψ (g*a) b) := by
      rw [← X.multiplier_assoc x g b, ex]; ac_rfl
    _ = _ := by rw [X.multiplier_assoc]; ac_rfl

/-- The correction factors compose under repeated conjugation. -/
theorem conjugationFactor_mul (g h : G) (a : A) :
    conjugationFactor ψ (g*h) a =
      conjugationFactor ψ g (MulAut.conjNormal h a) * conjugationFactor ψ h a := by
  let x : G := MulAut.conjNormal h a
  let y : G := MulAut.conjNormal g (MulAut.conjNormal h a)
  have ex : x * h = h * a := conjugation_push _ _
  have ey : y * g = g * x := conjugation_push _ _
  unfold conjugationFactor
  rw [map_mul, MulAut.mul_apply, div_mul_div_comm, div_eq_div_iff_mul_eq_mul]
  change ψ (g*h) a * (ψ y g * ψ x h) = ψ g x * ψ h a * ψ y (g*h)
  apply mul_left_cancel (a := ψ g h)
  calc
    _ = (ψ g h * ψ (g*h) a) * (ψ y g * ψ x h) := by ac_rfl
    _ = ψ h a * ψ y g * (ψ x h * ψ g (x*h)) := by
      rw [X.multiplier_assoc, ex]; ac_rfl
    _ = ψ h a * ψ g x * (ψ y g * ψ (y*g) h) := by
      rw [← X.multiplier_assoc g x h, ey]; ac_rfl
    _ = _ := by rw [X.multiplier_assoc]; ac_rfl

variable {χ : A → kˣ} (mul : ∀ a b : A, χ a * χ b = ψ a b * χ (a*b))

/-- Translation of the chosen projective character, as an ordinary
character of the normal subgroup. The inverse implements a left action. -/
def characterTranslation (X : ProjectiveRep ψ) [Nontrivial X.V]
    (mul : ∀ a b : A, χ a * χ b = ψ a b * χ (a*b)) (g : G) : A →* kˣ := by
  let f := fun a : A => conjugationFactor ψ g⁻¹ a * χ (MulAut.conjNormal g⁻¹ a) / χ a
  have prod (a b : A) : f (a*b) = f a * f b := by
    dsimp only [f]
    rw [div_mul_div_comm, mul_mul_mul_comm, mul, mul, map_mul, ← mul_assoc,
      X.conjugationFactor_prod, mul_assoc, mul_div_mul_left_eq_div]
  exact ⟨⟨f, mul_left_cancel (show f 1 * f 1 = f 1 * 1 by
    rw [← prod, one_mul, mul_one])⟩, prod⟩

theorem characterTranslation_apply (mul : ∀ a b : A, χ a * χ b = ψ a b * χ (a*b))
    (g : G) (a : A) :
    X.characterTranslation mul g a =
      conjugationFactor ψ g⁻¹ a * χ (MulAut.conjNormal g⁻¹ a) / χ a := rfl

include mul in
theorem characterTranslation_mul (g h : G) (a : A) :
    X.characterTranslation mul (g*h) a =
      X.characterTranslation mul h (MulAut.conjNormal g⁻¹ a) *
        X.characterTranslation mul g a := by
  rw [X.characterTranslation_apply, X.characterTranslation_apply, X.characterTranslation_apply,
    mul_inv_rev, X.conjugationFactor_mul, map_mul, MulAut.mul_apply, div_mul_div_comm,
    div_eq_div_iff_mul_eq_mul]
  exact (show ∀ w x y z t : kˣ, (w * x * y) * (z * t) = (w * y * (x * z)) * t by
    intros; ac_rfl) _ _ _ _ _

end CatLib.ProjectiveRep
