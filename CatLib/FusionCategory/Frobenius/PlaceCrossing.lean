/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 08:35:51 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PlaceCoherence

/-! # The rightmost Artin generator and crossings of arbitrary words -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Alexander
open CategoryTheory MonoidalCategory BraidedCategory BraidPadding ArtinBraid
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {C : Type*} [Category* C] [MonoidalCategory C] {T : C}

variable {P : Slots T} {m n : ℕ} {A B D E : Word C} [BraidedCategory C]

namespace Tracked

omit [BraidedCategory C] in
private theorem place_two {X Y : C} {i : X ⟶ T} {j : Y ⟶ T}
    (hi : i ∈ P X) (hj : j ∈ P Y) (m : ℕ) :
    Place P m (.pair (.atom X) (.atom Y)) (m+2)
      (word T m ◁ (i ⊗ₘ j) ≫ (α_ _ _ _).inv) := by
  rw [← id_tensorHom,associator_inv_naturality,id_tensorHom,MonoidalCategory.tensorHom_def]
  exact (Place.atom m X hi).pair (Place.atom _ Y hj)

private theorem last {X Y : C} (i : X ⟶ T) (j : Y ⟶ T) (m : ℕ) :
    word T m ◁ (β_ X Y).hom ≫ (word T m ◁ (j ⊗ₘ i) ≫ (α_ _ _ _).inv) =
      (word T m ◁ (i ⊗ₘ j) ≫ (α_ _ _ _).inv) ≫
        move T (generator (m+2) ⟨0, by omega⟩) := by
  unfold move
  rw [action_generator]
  change _ = _ ≫ (lastCrossing T (word T m)).hom
  simp only [lastCrossing,Iso.trans_hom,whiskerLeftIso_hom,Iso.symm_hom,Category.assoc,
    Iso.inv_hom_id_assoc,← whiskerLeft_comp_assoc,braiding_naturality]

theorem atoms (P : Slots T) (X Y : C) :
    Tracked P (.pair (.atom X) (.atom Y)) (.pair (.atom Y) (.atom X)) (β_ X Y) := by
  constructor
  · intro m n k hk
    cases hk with
    | pair hy hx =>
      cases hy with
      | @atom _ _ j hj =>
        cases hx with
        | @atom _ _ i hi =>
          refine ⟨_,place_two hi hj m,generator (m+2) ⟨0,by omega⟩,?_⟩
          have h := last i j m
          rw [← id_tensorHom (word T m) (j ⊗ₘ i),associator_inv_naturality,
            id_tensorHom,MonoidalCategory.tensorHom_def] at h
          exact h
  · intro m n k hk
    cases hk with
    | pair hx hy =>
      cases hx with
      | @atom _ _ i hi =>
        cases hy with
        | @atom _ _ j hj =>
          let b := generator (m+2) ⟨0, by omega⟩
          refine ⟨_,place_two hj hi m,b⁻¹,?_⟩
          have h := last i j m
          rw [← id_tensorHom (word T m) (i ⊗ₘ j),associator_inv_naturality,
            id_tensorHom,MonoidalCategory.tensorHom_def (word T m ◁ i) j] at h
          apply (cancel_mono (move T b)).mp
          dsimp only [Word.obj,b]
          erw [Category.assoc,← h,← whiskerLeft_comp_assoc,Iso.inv_hom_id,whiskerLeft_id,
            Category.id_comp,Category.assoc]
          have hm : move T b⁻¹ ≫ move T b = 𝟙 _ := by
            rw [move,move,map_inv,Aut.inv_asIso,Iso.symm_hom,Iso.inv_hom_id]
          erw [hm,Category.comp_id]


theorem of_hom {e f : A.obj ≅ B.obj} (h : Tracked P A B e) (he : f.hom = e.hom) :
    Tracked P A B f := (Iso.ext he : f = e) ▸ h

theorem braid (P : Slots T) (A B : Word C) :
    Tracked P (.pair A B) (.pair B A) (β_ A.obj B.obj) := by
  induction A generalizing B with
  | nil => exact ((left P B).trans (right P B).symm).of_hom (braiding_tensorUnit_left _)
  | atom X =>
    induction B with
    | nil => exact ((right P _).trans (left P _).symm).of_hom (braiding_tensorUnit_right _)
    | atom Y => exact atoms P X Y
    | pair B D hb hd =>
      apply ((assoc P (.atom X) B D).symm.trans
        ((hb.tensor (refl P D)).trans ((assoc P B (.atom X) D).trans
          (((refl P B).tensor hd).trans (assoc P B D (.atom X)).symm)))).of_hom
      simp only [Word.obj,braiding_tensor_right_hom,Iso.trans_hom,Iso.symm_hom,
        tensorIso_hom,Iso.refl_hom,id_tensorHom,tensorHom_id]
  | pair A D ha hd =>
    apply ((assoc P A D B).trans (((refl P A).tensor (hd B)).trans
      ((assoc P A B D).symm.trans (((ha B).tensor (refl P D)).trans
        (assoc P B A D))))).of_hom
    simp only [Word.obj,braiding_tensor_left_hom,Iso.trans_hom,Iso.symm_hom,
      tensorIso_hom,Iso.refl_hom,id_tensorHom,tensorHom_id]

end Tracked

end CatLib.Frobenius.Alexander
