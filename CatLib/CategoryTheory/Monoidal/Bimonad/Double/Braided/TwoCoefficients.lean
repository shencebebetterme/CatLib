/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 18:38:36 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Identity
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Iteration
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double

/-! # The tensor square of the ordinary coend represents two-variable coactions -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble.Braided.Coefficient
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
open BraidedCategory
set_option maxHeartbeats 550000
open Bimonad
variable [BraidedCategory C] [RigidCategory C] (p : Universal (𝟭 C) (𝟭 C))

local notation "H" => Universal.obj p

def coaction : Family (tensor C) (tensor C) (H ⊗ H) where
  app z := (p.part.app z.1 ⊗ₘ p.part.app z.2) ≫ tensorμ z.1 H z.2 H
  naturality z w f := by
    change (f.1 ⊗ₘ f.2) ≫ _ ≫ _ = (_ ≫ _) ≫ (f.1 ⊗ₘ f.2) ▷ _
    have h {X Y : C} (g : X ⟶ Y) : g ≫ p.part.app Y = p.part.app X ≫ g ▷ H :=
      p.part.natural g
    rw [tensorHom_comp_tensorHom_assoc,h,h,← tensorHom_comp_tensorHom,assoc,assoc]
    apply congrArg (_ ≫ ·)
    simpa only [tensorHom_id,id_whiskerRight] using tensorμ_natural f.1 (𝟙 H) f.2 (𝟙 H)

variable (P : Centralizer (𝟭 C))

abbrev base := (P (𝟙_ C)).pre (unitor C)

def two : Universal (tensor C) (tensor C) :=
  (P.step (𝟙_ C) (A := 𝟭 C) (B := 𝟭 C)
    (right (base P) (P (𝟙_ C)).obj)).pre (Functor.isoWhiskerLeft (tensor C) (unitor C))

theorem two_part : (two P).part = coaction (base P) := by
  apply NatTrans.ext
  funext z
  obtain ⟨X,Y⟩ := z
  change (λ_ (X ⊗ Y)).inv ≫ (α_ (𝟙_ C) X Y).inv ≫
      (P (𝟙_ C)).part.app X ▷ Y ≫ (α_ _ _ _).hom ≫
      X ◁ (right (base P) (P (𝟙_ C)).obj).part.app Y ≫ (α_ _ _ _).inv =
    ((base P).part.app X ⊗ₘ (base P).part.app Y) ≫ tensorμ _ _ _ _
  rw [right_part,MonoidalCategory.tensorHom_def,tensorμ]
  have t (X : C) : (base P).part.app X = (λ_ X).inv ≫ (P (𝟙_ C)).part.app X := rfl
  rw [t,t]
  monoidal

theorem base_eq : base (based p) = p := by
  unfold base
  rw [based_unit]
  cases p with
  | mk X a b =>
    change (⟨X,(leftUnitorNatIso C).inv ≫ (leftUnitorNatIso C).hom ≫ a,_⟩ :
      Universal (𝟭 C) (𝟭 C)) = _
    congr 1
    exact Iso.inv_hom_id_assoc _ _

def square : Universal (tensor C) (tensor C) where
  obj := H ⊗ H
  part := coaction p
  bij N := by
    rw [← base_eq p,← two_part]
    exact (two (based p)).bij _

end CatLib.HopfDouble.Braided.Coefficient
