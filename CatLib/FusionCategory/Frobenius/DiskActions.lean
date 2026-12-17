/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 11:03:28 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiskPlacement
public import CatLib.FusionCategory.Frobenius.DiskModel
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Action of the two subdisk braid groups on a concatenation -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits ArtinBraid ColoredBraid
open BraidPadding (addStrand addStrand_generator)
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    {I : Type*} [Fintype I] (F : I → C) {n m : ℕ}

theorem block_add (a b : Fin n → I) (x : I) (g : GroupOn n) :
    block F (append a x) (append b x) (addStrand n g) = block F a b g ▷ F x := by
  change (incl F a ⊗ₘ biproduct.ι F x) ≫ BraidPadding.move (⨁ F) (addStrand n g) ≫
    (proj F b ⊗ₘ biproduct.π F x) = _
  rw [BraidPadding.move_addStrand,whiskerRight_comp_tensorHom,tensorHom_comp_tensorHom,
    biproduct.ι_π_self,tensorHom_id]
  rfl

theorem front_action (a a' : Fin n → I) (b : Fin m → I) (g : GroupOn n) :
    (concatIso F a b).hom ≫ block F (concat a b) (concat a' b) (front n m g) =
      block F a a' g ▷ word F b ≫ (concatIso F a' b).hom := by
  induction m with
  | zero => exact (rightUnitor_naturality _).symm
  | succ m ih =>
    let d := b ∘ Fin.succ
    change ((α_ _ _ _).inv ≫ (concatIso F a d).hom ▷ F (b 0)) ≫
      block F (append (concat a d) (b 0)) (append (concat a' d) (b 0))
        (addStrand _ (front n m g)) =
      block F a a' g ▷ (word F d ⊗ F (b 0)) ≫
        (α_ _ _ _).inv ≫ (concatIso F a' d).hom ▷ F (b 0)
    rw [block_add,Category.assoc,← comp_whiskerRight,ih,comp_whiskerRight,
      associator_inv_naturality_left_assoc]

omit [BraidedCategory C] in
private theorem move_last {A B X U V : C} (e : A ⊗ B ⟶ X) (f : U ⊗ V ⟶ V ⊗ U) :
    ((α_ A (B ⊗ U) V).inv ≫ ((α_ A B U).inv ≫ e ▷ U) ▷ V) ≫
      (α_ X U V).hom ≫ X ◁ f ≫ (α_ X V U).inv =
    A ◁ ((α_ B U V).hom ≫ B ◁ f ≫ (α_ B V U).inv) ≫
      (α_ A (B ⊗ V) U).inv ≫ ((α_ A B V).inv ≫ e ▷ V) ▷ U := by
  simp only [comp_whiskerRight,Category.assoc]
  rw [associator_naturality_left_assoc,← whisker_exchange_assoc,associator_inv_naturality_left]
  monoidal

omit [BraidedCategory C] in
private theorem move_deeper {A B X U D Y : C} (e : A ⊗ B ⟶ X) (d : A ⊗ D ⟶ Y)
    (f : B ⟶ D) (g : X ⟶ Y) (h : e ≫ g = A ◁ f ≫ d) :
    ((α_ A B U).inv ≫ e ▷ U) ≫ g ▷ U = A ◁ f ▷ U ≫ (α_ A D U).inv ≫ d ▷ U := by
  rw [Category.assoc,← comp_whiskerRight,h,comp_whiskerRight]
  monoidal

theorem back_action (a : Fin n → I) {b d : Fin m → I} (g : GroupOn m)
    (h : d ∘ endpointPerm m g = b) :
    (concatIso F a b).hom ≫ block F (concat a b) (concat a d) (back n m g) =
      word F a ◁ block F b d g ≫ (concatIso F a d).hom := by
  refine block_induction (fun {m} b d g =>
    (concatIso F a b).hom ≫ block F (concat a b) (concat a d) (back n m g) =
      word F a ◁ block F b d g ≫ (concatIso F a d).hom) ?_ ?_ ?_ ?_ ?_ g h
  · intros; simp [block,move]
  · intro r w i j
    rw [back_generator,block_zero F w]
    erw [block_zero F (concat a w) i j]
    exact move_last (concatIso F a w).hom (β_ (F i) (F j)).hom
  · intro r w z i k ih
    rw [back_generator] at ih ⊢
    rw [block_succ F w z]
    erw [block_succ F (concat a w) (concat a z) i (depth n r k)]
    exact move_deeper (U := F i) _ _ _ _ ih
  · intro r w y z c d' hmid _ ih jh
    have hd' := match_back a y d'
    rw [hmid] at hd'
    rw [map_mul,block_mul F _ _ _ _ _ hd',block_mul F _ _ _ _ _ hmid,
      ← Category.assoc,ih,Category.assoc,jh,whiskerLeft_comp,Category.assoc]
  · intro r w z b' hb ih
    have hb' := match_back a z b'
    rw [hb] at hb'
    let := block_isIso F _ _ _ hb'
    apply (cancel_mono (block F (concat a w) (concat a z) (back n r b'))).mp
    rw [map_inv,Category.assoc,Category.assoc,ih,← Category.assoc (word F a ◁ _),← whiskerLeft_comp,
      ← block_mul F z w z b' b'⁻¹ (matching_inverse hb),
      ← block_mul F _ _ _ _ _ (matching_inverse hb'),mul_inv_cancel,mul_inv_cancel]
    simp [block,move]

end CatLib.Frobenius.Disk
