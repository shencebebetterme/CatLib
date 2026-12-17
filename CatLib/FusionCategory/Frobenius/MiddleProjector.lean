/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 01:01:32 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BarResolution

/-! # Restricting the middle slots of the two-sided bar

Take an idempotent whose image is closed under multiplication. Applying
it in every middle slot selects a subcomplex. The idempotents themselves
need not commute with the differential.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hochschild.Bar
open CategoryTheory MonoidalCategory MonObj Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {C : Type*} [Category* C] [MonoidalCategory C] (B : C) [MonObj B]
    (P : Bimod (Mon.mk B) (Mon.mk B)) (p : B ⟶ B)
    (hp : p ≫ p = p) (hc : (p ⊗ₘ p) ≫ μ[B] ≫ p = (p ⊗ₘ p) ≫ μ[B])

/-- Fix the initial coefficient, apply p to each subsequent slot. -/
def selectSlots : (n : ℕ) → (word B P n).X ⟶ (word B P n).X
  | 0 => 𝟙 _
  | n+1 => selectSlots n ⊗ₘ p

local notation "e" => selectSlots B P p

theorem select_succ (n : ℕ) : e (n+1) = e n ⊗ₘ p := rfl

include hp in
theorem select_idem (n : ℕ) : e n ≫ e n = e n := by
  induction n with
  | zero => exact Category.id_comp _
  | succ n ih => rw [select_succ, tensorHom_comp_tensorHom, ih, hp]

theorem select_left (n : ℕ) :
    (word B P n).actLeft ≫ e n = B ◁ e n ≫ (word B P n).actLeft := by
  induction n with
  | zero =>
    change P.actLeft ≫ 𝟙 P.X = B ◁ 𝟙 P.X ≫ P.actLeft
    rw [Category.comp_id, whiskerLeft_id, Category.id_comp]
  | succ n ih =>
    rw [select_succ]
    change extend B (word B P n).actLeft ≫ _ = _ ≫ extend B (word B P n).actLeft
    rw [MonoidalCategory.tensorHom_def, ← Category.assoc, extend_map B ih,
      Category.assoc, whiskerLeft_comp, Category.assoc]
    congr 1
    rw [extend, Category.assoc, ← whisker_exchange, associator_inv_naturality_right_assoc]

/-- The two outside slots carry the left and right bimodule actions. -/
def middleProjector (n : ℕ) : word B P (n+1) ⟶ word B P (n+1) where
  hom := e n ▷ B
  left_act_hom := extend_map B (select_left B P p n)
  right_act_hom := right_map B _

include hp in
theorem middleProjector_idem (n : ℕ) :
    middleProjector B P p n ≫ middleProjector B P p n = middleProjector B P p n := by
  apply Bimod.hom_ext
  change e n ▷ B ≫ e n ▷ B = e n ▷ B
  rw [← comp_whiskerRight, select_idem B P p hp]

include hp in
theorem select_right (n : ℕ) (q : B ⟶ B)
    (h : (p ⊗ₘ q) ≫ μ[B] ≫ q = (p ⊗ₘ q) ≫ μ[B]) :
    (e (n+1) ⊗ₘ q) ≫ (word B P (n+1)).actRight ≫ (e n ⊗ₘ q) =
      (e (n+1) ⊗ₘ q) ≫ (word B P (n+1)).actRight := by
  rw [select_succ]
  change _ ≫ right B (word B P n).X ≫ _ = _ ≫ right B (word B P n).X
  rw [right, Category.assoc, associator_naturality_assoc, associator_naturality_assoc,
    whiskerLeft_comp_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_whiskerLeft,
    select_idem B P p hp, h]

variable [Preadditive C] [MonoidalPreadditive C]
attribute [local instance] bimodPreadditive

private theorem d_succ_hom_add (n : ℕ) :
    (d B P (n+1)).hom = ((stepFunctor B).map (d B P n)).hom +
      (-1 : ℤ) ^ (n+1) • (last B (word B P (n+1))).hom := by
  rw [d_succ]; rfl

include hp hc in
theorem select_d (n : ℕ) (q : B ⟶ B) (hq : q ≫ q = q)
    (h : (p ⊗ₘ q) ≫ μ[B] ≫ q = (p ⊗ₘ q) ≫ μ[B]) :
    (e (n+1) ⊗ₘ q) ≫ (d B P (n+1)).hom ≫ (e n ⊗ₘ q) =
      (e (n+1) ⊗ₘ q) ≫ (d B P (n+1)).hom := by
  induction n generalizing q
  all_goals
    rw [d_succ_hom_add, Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_add,
      Preadditive.zsmul_comp, Preadditive.comp_zsmul, Preadditive.comp_zsmul]
    refine congrArg₂ (· + ·) ?_
      (congrArg ((-1 : ℤ) ^ (_+1) • ·) (select_right B P p hp _ q h))
    all_goals
      change (_ ⊗ₘ q) ≫ (d B P _).hom ▷ B ≫ (_ ⊗ₘ q) = (_ ⊗ₘ q) ≫ (d B P _).hom ▷ B
      rw [whiskerRight_comp_tensorHom, tensorHom_comp_tensorHom,
        tensorHom_comp_whiskerRight, hq]
  case zero => rw [show e 0 = 𝟙 _ from rfl, Category.comp_id]
  case succ n ih => exact congrArg (fun z => z ⊗ₘ q) (ih p hp hc)

include hp hc in
theorem middleProjector_d (n : ℕ) :
    middleProjector B P p (n+1) ≫ d B P (n+1) ≫ middleProjector B P p n =
      middleProjector B P p (n+1) ≫ d B P (n+1) := by
  apply Bimod.hom_ext
  have t := select_d B P p hp hc n (𝟙 B) (Category.id_comp _) (by rw [Category.comp_id])
  simp only [tensorHom_id] at t
  exact t

end CatLib.Frobenius.Hochschild.Bar
