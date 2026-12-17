/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 23:39:59 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BimoduleExact
import Mathlib.Tactic.Abel

/-! # The two-sided bar differential

Degree n of the augmented word is the coefficient bimodule followed by
n copies of B. Extend the preceding differential over the new last
slot and add the last multiplication with sign (-1)^n. The underlying
complex contracts by appending the algebra unit.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hochschild.Bar
open CategoryTheory MonoidalCategory MonObj Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C : Type*} [Category* C] [MonoidalCategory C] (B : C) [MonObj B]
local notation "D" => Bimod (Mon.mk B) (Mon.mk B)
variable (P : Bimod (Mon.mk B) (Mon.mk B))

/-- Forget the last action and adjoin a free right factor. -/
abbrev step : D := freeRightBimod B P.actLeft P.one_actLeft P.left_assoc

abbrev stepFunctor : D ⥤ D where
  obj := step B
  map {_ _} f :=
    { hom := f.hom ▷ B
      left_act_hom := extend_map B f.left_act_hom
      right_act_hom := right_map B f.hom }
  map_id M := Bimod.hom_ext _ _ (id_whiskerRight M.X B)
  map_comp f g := Bimod.hom_ext _ _ (comp_whiskerRight f.hom g.hom B)

/-- The last multiplication in a word. -/
def last : step B P ⟶ P where
  hom := P.actRight
  left_act_hom := by
    change extend B P.actLeft ≫ P.actRight = B ◁ P.actRight ≫ P.actLeft
    rw [extend, Category.assoc, P.middle_assoc, Iso.inv_hom_id_assoc]
  right_act_hom := by
    change right B P.X ≫ P.actRight = P.actRight ▷ B ≫ P.actRight
    rw [right, Category.assoc, P.right_assoc, Iso.hom_inv_id_assoc]

theorem last_natural {M N : D} (f : M ⟶ N) :
    last B M ≫ f = (stepFunctor B).map f ≫ last B N :=
  Bimod.hom_ext _ _ f.right_act_hom

theorem insert_last :
    insert B P.X ≫ (last B P).hom = 𝟙 _ := by
  change insert B P.X ≫ P.actRight = 𝟙 _
  rw [insert, Category.assoc, P.actRight_one, Iso.inv_hom_id]

/-- The coefficient in degree zero, followed by one more copy of B at every step. -/
abbrev word : ℕ → D := Nat.rec P (fun _ Q => step B Q)

variable [Preadditive C] [MonoidalPreadditive C]
attribute [local instance] bimodPreadditive

instance stepFunctor_additive : (stepFunctor B).Additive where
  map_add {_ _} f g := Bimod.hom_ext _ _ (MonoidalPreadditive.add_whiskerRight f.hom g.hom)

/-- The alternating sum counted from the last multiplication. -/
def reversed : (n : ℕ) → word B P (n + 1) ⟶ word B P n
  | 0 => last B P
  | n + 1 => last B (word B P (n + 1)) - (stepFunctor B).map (reversed n)

theorem reversed_succ (n : ℕ) :
    reversed B P (n + 1) = last B (word B P (n + 1)) -
      (stepFunctor B).map (reversed B P n) := rfl

theorem reversed_comp (n : ℕ) :
    reversed B P (n + 1) ≫ reversed B P n = 0 := by
  induction n with
  | zero =>
    rw [reversed_succ, Preadditive.sub_comp, last_natural]
    exact sub_self _
  | succ n ih =>
    rw [reversed_succ, Preadditive.sub_comp, last_natural, ← Preadditive.comp_sub,
      reversed_succ B P n, sub_sub_cancel, ← Functor.map_comp, ← reversed_succ, ih, Functor.map_zero]

def unitMap (n : ℕ) : (word B P n).X ⟶ (word B P (n + 1)).X :=
  insert B (word B P n).X

/-- Appending a unit contracts the underlying augmented complex. -/
theorem contraction (n : ℕ) :
    unitMap B P (n + 1) ≫ (reversed B P (n + 1)).hom +
      (reversed B P n).hom ≫ unitMap B P n = 𝟙 _ := by
  have h : (reversed B P (n + 1)).hom =
      (last B (word B P (n + 1))).hom - ((stepFunctor B).map (reversed B P n)).hom := by
    rw [reversed_succ]
    rfl
  rw [h, Preadditive.comp_sub]
  have e : unitMap B P (n + 1) ≫ (last B (word B P (n + 1))).hom = 𝟙 _ :=
    insert_last B _
  have t : unitMap B P (n + 1) ≫ ((stepFunctor B).map (reversed B P n)).hom =
      (reversed B P n).hom ≫ unitMap B P n := insert_natural B _
  rw [e, t, sub_add_cancel]

/-- Standard order of the alternating faces. In particular d₀ is the augmentation. -/
def d (n : ℕ) : word B P (n + 1) ⟶ word B P n :=
  (-1 : ℤ) ^ n • reversed B P n

theorem d_zero : d B P 0 = last B P := by
  rw [d, pow_zero, one_smul]
  rfl

theorem d_succ (n : ℕ) :
    d B P (n + 1) = (stepFunctor B).map (d B P n) +
      (-1 : ℤ) ^ (n + 1) • last B (word B P (n + 1)) := by
  rw [d, d, reversed_succ, Functor.map_zsmul, smul_sub, pow_succ, mul_neg_one, neg_smul,
    neg_smul, sub_neg_eq_add]
  exact add_comm _ _

theorem d_comp (n : ℕ) : d B P (n + 1) ≫ d B P n = 0 := by
  rw [d, d, Preadditive.zsmul_comp, Preadditive.comp_zsmul, reversed_comp, smul_zero, smul_zero]

end CatLib.Frobenius.Hochschild.Bar
