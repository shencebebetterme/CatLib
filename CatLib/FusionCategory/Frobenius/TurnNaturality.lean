/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 12:18:48 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ListTwist

/-! # Naturality of the turns in every disk -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk.Slots
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {C J : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    {D E : J → C} (p : ∀ i, D i ⟶ E i)

def tensorMap : (l : List J) → (obj D l ⟶ obj E l)
  | [] => 𝟙 _
  | x::xs => tensorMap xs ⊗ₘ p x

omit [BraidedCategory C] in
theorem tensorMap_retract (q : ∀ i, E i ⟶ D i) (l : List J)
    (h : ∀ i ∈ l, p i ≫ q i = 𝟙 _) : tensorMap p l ≫ tensorMap q l = 𝟙 _ := by
  induction l with
  | nil => simp [tensorMap]
  | cons a l ih =>
    simp only [tensorMap,tensorHom_comp_tensorHom,ih (fun i hi => h _ (List.mem_cons_of_mem _ hi)),
      h a (List.mem_cons_self ..),id_tensorHom_id]
    rfl

omit [BraidedCategory C] in
theorem natural_cut (u v : List J) :
    tensorMap p (u ++ v) ≫ (cut E u v).hom =
      (cut D u v).hom ≫ (tensorMap p v ⊗ₘ tensorMap p u) := by
  induction u with
  | nil =>
    change tensorMap p v ≫ (ρ_ _).inv = (ρ_ _).inv ≫ (tensorMap p v ⊗ₘ 𝟙 (𝟙_ C))
    rw [tensorHom_id,rightUnitor_inv_naturality]
  | cons a u ih =>
    change (tensorMap p (u ++ v) ⊗ₘ p a) ≫ (cut E u v).hom ▷ E a ≫
      (α_ _ _ _).hom = ((cut D u v).hom ▷ D a ≫ (α_ _ _ _).hom) ≫
      (tensorMap p v ⊗ₘ (tensorMap p u ⊗ₘ p a))
    rw [tensorHom_comp_whiskerRight_assoc,ih,Category.assoc,← associator_naturality,
      whiskerRight_comp_tensorHom_assoc]

variable (t : BraidingTwist C)
local notation "θ" => t.θ.hom.app

theorem natural_suffix (v z : List J) :
    tensorMap p (v ++ z) ≫ ((cut E v z).hom ≫ obj E z ◁ θ (obj E v) ≫ (cut E v z).inv) =
      ((cut D v z).hom ≫ obj D z ◁ θ (obj D v) ≫ (cut D v z).inv) ≫ tensorMap p (v ++ z) := by
  have h : tensorMap p v ≫ θ (obj E v) = θ (obj D v) ≫ tensorMap p v :=
    t.θ.hom.naturality _
  apply (cancel_mono (cut E v z).hom).mp
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id,natural_cut,Iso.inv_hom_id_assoc]
  rw [← Category.assoc,natural_cut,Category.assoc,tensorHom_comp_whiskerLeft,
    whiskerLeft_comp_tensorHom,h]

theorem natural_turn (u v z : List J) :
    tensorMap p (u ++ (v ++ z)) ≫ turn E t u v z =
      turn D t u v z ≫ tensorMap p (u ++ (v ++ z)) := by
  apply (cancel_mono (cut E u (v ++ z)).hom).mp
  simp only [turn,Category.assoc,Iso.inv_hom_id,Category.comp_id,natural_cut,Iso.inv_hom_id_assoc]
  rw [← Category.assoc,natural_cut,Category.assoc,tensorHom_comp_whiskerRight,
    whiskerRight_comp_tensorHom,natural_suffix]

instance turn_isIso (u v z : List J) : IsIso (turn D t u v z) := by
  unfold turn
  infer_instance

end CatLib.Frobenius.Disk.Slots
