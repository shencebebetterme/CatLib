/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 01:16:36 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MiddleProjector
public import CatLib.FusionCategory.Frobenius.BarScalars

/-! # A contraction from a section on the coefficient slot

A right-linear section over the selected subalgebra can be inserted
at the front. The last two faces cancel at each step. In positive
degrees the last slot can be arbitrary. A section up to a scalar
contracts multiplication by that scalar.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hochschild.Bar
open CategoryTheory MonoidalCategory MonObj Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {C : Type*} [Category* C] [MonoidalCategory C] (B : C) [MonObj B]
    (P : Bimod (Mon.mk B) (Mon.mk B)) (q : B ⟶ B) (v : P.X ⟶ P.X ⊗ B)
local notation "W" => word B P
local notation "e" => selectSlots B P q

def front : (n : ℕ) → (W n).X ⟶ (W (n+1)).X
  | 0 => v
  | n+1 => front n ▷ B

local notation "s" => front B P v

theorem front_succ (n : ℕ) : s (n+1) = s n ▷ B := rfl

theorem front_selected (hq : q ≫ q = q) (hv : v ≫ P.X ◁ q = v) (n : ℕ) :
    e n ≫ s n ≫ e (n+1) = e n ≫ s n := by
  induction n with
  | zero =>
    change 𝟙 P.X ≫ v ≫ (𝟙 P.X ⊗ₘ q) = 𝟙 P.X ≫ v
    rw [id_tensorHom, hv]
  | succ n ih =>
    rw [front_succ, select_succ B P q n, select_succ B P q (n+1),
      whiskerRight_comp_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_whiskerRight, hq, ih]

variable [Preadditive C] [MonoidalPreadditive C]
attribute [local instance] bimodPreadditive

def frontSum (n : ℕ) : (W (n+1)).X ⟶ (W (n+1)).X :=
  s (n+1) ≫ (d B P (n+1)).hom + (d B P n).hom ≫ s n

private theorem face_sum (n : ℕ) :
    (d B P (n+1)).hom = (d B P n).hom ▷ B +
      (-1 : ℤ) ^ (n+1) • (show (W (n+1)).X ⊗ B ⟶ (W n).X ⊗ B from right B (W n).X) := by
  rw [d_succ]; rfl

theorem frontSum_succ (n : ℕ) : frontSum B P v (n+1) = frontSum B P v n ▷ B := by
  have t : s (n+1+1) ≫ right B (W (n+1)).X =
      right B (W n).X ≫ s (n+1) := (right_map B (s n)).symm
  rw [frontSum, face_sum B P (n+1), Preadditive.comp_add, Preadditive.comp_zsmul, t,
    pow_succ (-1 : ℤ) (n+1), mul_neg_one, neg_smul]
  conv_lhs =>
    arg 2
    rw [face_sum B P n, Preadditive.add_comp, Preadditive.zsmul_comp]
  rw [frontSum, MonoidalPreadditive.add_whiskerRight, comp_whiskerRight,
    comp_whiskerRight, front_succ B P v (n+1), front_succ B P v n]
  abel

variable (a : 𝟙_ C ⟶ B)
    (hm : v ≫ P.actRight = Invariant.left B P a)
    (hr : P.X ◁ q ≫ P.actRight ≫ v = P.X ◁ q ≫ v ▷ B ≫ right B P.X)

include hm hr in
theorem frontSum_selected (n : ℕ) :
    e (n+1) ≫ frontSum B P v n =
      e (n+1) ≫ Invariant.left B (W (n+1)) a := by
  induction n with
  | zero =>
    rw [frontSum, face_sum, d_zero, pow_one, neg_one_smul]
    change (𝟙 P.X ⊗ₘ q) ≫ (v ▷ B ≫ (P.actRight ▷ B + -right B P.X) + P.actRight ≫ v) =
      (𝟙 P.X ⊗ₘ q) ≫ Invariant.left B (step B P) a
    rw [id_tensorHom, left_step, Preadditive.comp_add, Preadditive.comp_add,
      Preadditive.comp_neg, Preadditive.comp_add, Preadditive.comp_neg, hr, ← comp_whiskerRight,
      hm, add_assoc, neg_add_cancel, add_zero]
  | succ n ih =>
    rw [frontSum_succ, select_succ B P q (n+1)]
    change _ = _ ≫ Invariant.left B (step B (W (n+1))) a
    rw [left_step, tensorHom_comp_whiskerRight, tensorHom_comp_whiskerRight, ih]

include hm hr in
theorem front_contraction (n : ℕ) :
    (middleProjector B P q (n+1)).hom ≫ frontSum B P v (n+1) =
      (middleProjector B P q (n+1)).hom ≫ Invariant.left B (W (n+1+1)) a := by
  rw [frontSum_succ]
  change e (n+1) ▷ B ≫ _ = e (n+1) ▷ B ≫ Invariant.left B (step B (W (n+1))) a
  rw [left_step, ← comp_whiskerRight, ← comp_whiskerRight, frontSum_selected B P q v a hm hr]

omit [Preadditive C] [MonoidalPreadditive C] in
theorem front_closed (hq : q ≫ q = q) (hv : v ≫ P.X ◁ q = v) (n : ℕ) :
    (middleProjector B P q n).hom ≫ s (n+1) ≫ (middleProjector B P q (n+1)).hom =
      (middleProjector B P q n).hom ≫ s (n+1) := by
  change e n ▷ B ≫ s n ▷ B ≫ e (n+1) ▷ B = e n ▷ B ≫ s n ▷ B
  simp only [← comp_whiskerRight, front_selected B P q v hq hv]

end CatLib.Frobenius.Hochschild.Bar
