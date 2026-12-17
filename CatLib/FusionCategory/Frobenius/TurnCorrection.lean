/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 12:28:28 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TurnWeights

/-! # Removing individual twists on each tensor summand -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits ArtinBraid ColoredBraid Intervals
open BraidPadding (fullTwist full_pure)
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {I C : Type*} [Category.{0} C] [FusionCategory ℂ C] [BraidedCategory C]
    [Fintype I] {F : I → C} {X Y Z : C} {i d n m : ℕ}

open Boundary FusionCenter
namespace Slots
variable {J : Type*} {D : J → C} (t : BraidingTwist C) (Y : C)

local notation "θ" => t.θ.hom.app

def inside (D : J → C) (u v z : List J) (a : obj D v ⟶ obj D v) :
    obj D (u ++ (v ++ z)) ⟶ obj D (u ++ (v ++ z)) :=
  (cut D u (v ++ z)).hom ≫
    ((cut D v z).hom ≫ obj D z ◁ a ≫ (cut D v z).inv) ▷ obj D u ≫
    (cut D u (v ++ z)).inv

def unframed (D : J → C) (u v z : List J) :=
  inside D u v z (θ (obj D v) ≫ correction t D v)

instance correction_iso (l : List J) : IsIso (correction t D l) := by
  induction l with
  | nil => exact inferInstanceAs (IsIso (𝟙 (𝟙_ C)))
  | cons j l ih =>
    change IsIso (correction t D l ⊗ₘ t.θ.inv.app (D j))
    infer_instance

instance unframed_iso (u v z : List J) : IsIso (unframed t D u v z) := by
  unfold unframed inside
  infer_instance

omit [BraidedCategory C] in
private theorem suffix {v z : List J} {f a b g k} {c : ℂ}
    (e : f ≫ (cut D v z).hom = (cut D v z).hom ≫ (k ⊗ₘ g))
    (eq : a ≫ g = c • (g ≫ b)) :
    ((cut D v z).hom ≫ obj D z ◁ a ≫ (cut D v z).inv) ≫ f =
      c • (f ≫ ((cut D v z).hom ≫ obj D z ◁ b ≫ (cut D v z).inv)) := by
  apply (cancel_mono (cut D v z).hom).mp
  simp only [Linear.smul_comp,Category.assoc,Iso.inv_hom_id,Category.comp_id,e,
    Iso.inv_hom_id_assoc]
  rw [← Category.assoc f,e,Category.assoc,tensorHom_comp_whiskerLeft,
    whiskerLeft_comp_tensorHom,eq,MonoidalCategory.tensorHom_def,
    MonoidalLinear.whiskerLeft_smul,Linear.comp_smul,Linear.comp_smul,
    MonoidalCategory.tensorHom_def]

omit [BraidedCategory C] in
private theorem around {u v z : List J} {f a b g k} {c : ℂ}
    (e : f ≫ (cut D u (v ++ z)).hom = (cut D u (v ++ z)).hom ≫ (k ⊗ₘ g))
    (eq : ((cut D v z).hom ≫ obj D z ◁ a ≫ (cut D v z).inv) ≫ k =
      c • (k ≫ ((cut D v z).hom ≫ obj D z ◁ b ≫ (cut D v z).inv))) :
    inside D u v z a ≫ f = c • (f ≫ inside D u v z b) := by
  apply (cancel_mono (cut D u (v ++ z)).hom).mp
  simp only [inside,Linear.smul_comp,Category.assoc,Iso.inv_hom_id,Category.comp_id,e,
    Iso.inv_hom_id_assoc]
  rw [← Category.assoc f,e,Category.assoc,tensorHom_comp_whiskerRight,
    whiskerRight_comp_tensorHom,eq,MonoidalCategory.tensorHom_def,
    MonoidalLinear.smul_whiskerRight,Linear.smul_comp,Linear.comp_smul,
    MonoidalCategory.tensorHom_def]

theorem compare (u v z : List J) {f} (h : Axis t D (u ++ (v ++ z)) f) :
    turn D t u v z ≫ f = f ≫ turn D t u v z ∧
    ∃ c : ℂ, c ≠ 0 ∧ unframed t D u v z ≫ f = c • (f ≫ turn D t u v z) := by
  obtain ⟨_,k,_,hk,eu⟩ := Axis.split t (u := u) h
  obtain ⟨g,_,hg,_,ev⟩ := Axis.split t (u := v) hk
  obtain ⟨c,hc,he⟩ := Axis.weight t hg
  have nat : g ≫ θ (obj D v) = θ (obj D v) ≫ g := t.θ.hom.naturality _
  change inside D u v z (θ (obj D v)) ≫ f = f ≫ inside D u v z (θ (obj D v)) ∧ _
  constructor
  · simpa only [one_smul] using around eu (suffix ev
      (show θ (obj D v) ≫ g = (1 : ℂ) • (g ≫ θ (obj D v)) by rw [one_smul,nat]))
  · refine ⟨c,hc,around eu (suffix ev ?_)⟩
    rw [Category.assoc,he,Linear.comp_smul,nat]

end Slots
end CatLib.Frobenius.Disk
