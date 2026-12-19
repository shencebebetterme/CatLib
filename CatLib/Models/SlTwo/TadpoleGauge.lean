/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:55:59 +08:00
-/
module

public import CatLib.Models.SlTwo.TadpoleTrace

/-! # Matching adjunctions by rescaling individual edges -/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.Tadpole
open CategoryTheory MonoidalCategory TensorLink
open scoped Classical
set_option maxHeartbeats 1500000
variable {r : ℕ}
local notation "J" => Fin (r+1)
open Category Limits MonoidalPreadditive
set_option synthInstance.maxSize 4096
set_option backward.defeqAttrib.useBackward true
variable {k : Type} [Field k] [IsAlgClosed k]
    {C : Type*} [Category.{0} C] [FusionCategory k C] {X : C} (G : Graph k r X)
variable {D : Type*} [Category.{0} D] [FusionCategory k D] {Y : D}
    [ExactPairing X X] [ExactPairing Y Y] {G} {H : Graph k r Y}
    (B : Edges G) (T : Edges H)
set_option backward.isDefEq.respectTransparency false

def Matched (s : J → J → kˣ) :=
  ∀ i j : J, step i j ≠ 0 →
    (B.a i j : k) = (T.a i j : k) * ((s i j : k) * (s j i : k))

private theorem root (x : kˣ) : ∃ y : kˣ, (y : k) * y = x := by
  obtain ⟨y,h⟩ := IsAlgClosed.exists_pow_nat_eq (x : k) (by decide : 0 < 2)
  rw [sq] at h
  have hy : y ≠ 0 := by
    rintro rfl
    exact x.ne_zero (by rw [← h,zero_mul])
  exact ⟨Units.mk0 _ hy,h⟩

theorem match_of_ratio (h : ∀ i j : J, step i j ≠ 0 →
    (B.a i j : k) / (B.a j i : k) = (T.a i j : k) / (T.a j i : k)) :
    ∃ s, Matched B T s := by
  choose t ht using (root (k := k))
  refine ⟨fun i j => t (B.a i j / T.a i j),fun i j n => ?_⟩
  have w : B.a i j / T.a i j = B.a j i / T.a j i := by
    apply Units.ext
    simp only [Units.val_div_eq_div_val]
    rw [div_eq_div_iff (Units.ne_zero _) (Units.ne_zero _),mul_comm (B.a j i : k)]
    exact (div_eq_div_iff (Units.ne_zero _) (Units.ne_zero _)).mp (h i j n)
  dsimp only
  rw [← w,ht,Units.val_div_eq_div_val,mul_div_cancel₀ _ (Units.ne_zero _)]

open FusionCenter
variable [BraidedCategory C] [BraidedCategory D]

theorem match_of_dim (R : RibbonStructure C) (S : RibbonStructure D)
    (c : ∃ a : k, ∀ (Z : C) (m : Z ⊗ X ⟶ Z ⊗ X),
      pivotalPartialRight R.toBraidingTwist.toPivotal m = a • (cup Z X ≫ m ▷ X ≫ cap Z X))
    (d : ∃ a : k, ∀ (Z : D) (m : Z ⊗ Y ⟶ Z ⊗ Y),
      pivotalPartialRight S.toBraidingTwist.toPivotal m = a • (cup Z Y ≫ m ▷ Y ≫ cap Z Y))
    (h : ∀ i, ribbonSimpleDimensionOver k R (G.label i) =
      ribbonSimpleDimensionOver k S (H.label i)) :
    ∃ s, Matched B T s := by
  apply match_of_ratio
  intro i j n
  rw [B.ratio R c i j n,T.ratio S d i j n,h,h]

end CatLib.SlTwo.Tadpole
