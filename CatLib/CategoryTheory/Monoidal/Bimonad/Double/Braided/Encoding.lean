/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 18:39:40 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Braided.TwoCoefficients
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Braided.RightAction

/-! # Encoding a Hopf monad R-matrix by a morphism on the coend -/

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
variable {A : C} [BimonObj A]
local notation "H" => Universal.obj p
local notation "R" => Augmented.T (RightAlgebra.action A)

omit [RigidCategory C] in
@[reassoc]
theorem slide {X Y X' Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') (U V : C) :
    (f ▷ U ⊗ₘ g ▷ V) ≫ tensorδ X' Y' U V =
      tensorδ X Y U V ≫ (f ⊗ₘ g) ▷ (U ⊗ V) := by
  rw [← id_comp ((f ▷ U ⊗ₘ g ▷ V) ≫ _),← tensorδ_tensorμ X Y U V,assoc,
    ← tensorμ_natural_left_assoc,tensorμ_tensorδ,comp_id]

def straight (r : Exchange (R)) : Family (tensor C) (tensor C) (A ⊗ A) where
  app z := r.app z.1 z.2 ≫ tensorδ z.2 z.1 A A ≫ (β_ z.1 z.2).inv ▷ (A ⊗ A)
  naturality z w h := by
    change (h.1 ⊗ₘ h.2) ≫ r.app _ _ ≫ _ ≫ _ =
      (_ ≫ _ ≫ _) ≫ (h.1 ⊗ₘ h.2) ▷ (A ⊗ A)
    rw [r.natural_assoc]
    have e (X Y : C) (g : X ⟶ Y) : (R).map g = g ▷ A := rfl
    simp only [e,assoc,slide_assoc,← comp_whiskerRight,braiding_inv_naturality]

def encode (r : Exchange (R)) : H ⊗ H ⟶ A ⊗ A :=
  (square p).desc (straight r)

def decode (r : H ⊗ H ⟶ A ⊗ A) (X Y : C) :
    X ⊗ Y ⟶ (Y ⊗ A) ⊗ (X ⊗ A) :=
  (p.part.app X ⊗ₘ p.part.app Y) ≫ tensorμ X H Y H ≫
    ((β_ X Y).hom ⊗ₘ r) ≫ tensorμ Y X A A

theorem formula (r : Exchange (R)) (X Y : C) :
    decode p (encode p r) X Y = r.app X Y := by
  have h : ((p.part.app X ⊗ₘ p.part.app Y) ≫ tensorμ X H Y H) ≫
      (X ⊗ Y) ◁ encode p r =
      r.app X Y ≫ tensorδ Y X A A ≫ (β_ X Y).inv ▷ (A ⊗ A) :=
    (square p).fac (straight r) (X,Y)
  rw [decode,MonoidalCategory.tensorHom_def' (β_ X Y).hom,assoc,← assoc,
    ← assoc,h,assoc,assoc,← comp_whiskerRight_assoc,Iso.inv_hom_id,id_whiskerRight,
    id_comp,tensorδ_tensorμ]
  exact comp_id _

omit [BimonObj A] in
theorem straighten (r : H ⊗ H ⟶ A ⊗ A) (X Y : C) :
    decode p r X Y ≫ tensorδ Y X A A ≫ (β_ X Y).inv ▷ (A ⊗ A) =
      (square p).part.app (X,Y) ≫ (X ⊗ Y) ◁ r := by
  unfold decode
  rw [assoc,assoc,assoc,tensorμ_tensorδ_assoc,MonoidalCategory.tensorHom_def' (β_ X Y).hom,
    assoc,← comp_whiskerRight,Iso.hom_inv_id,id_whiskerRight,comp_id]
  exact (assoc _ _ _).symm

theorem unique (r : Exchange (R)) (u : H ⊗ H ⟶ A ⊗ A)
    (h : ∀ X Y, decode p u X Y = r.app X Y) : u = encode p r := by
  apply (square p).hom_ext
  rintro ⟨X,Y⟩
  change _ ≫ (X ⊗ Y) ◁ u = _ ≫ (X ⊗ Y) ◁ encode p r
  rw [← straighten,← straighten,h,formula]

def matrix (r : RMatrix (R)) := encode p r.R

theorem right_crossing (r : RMatrix (R)) (M N : (R).Algebra) :
    (r.braiding.braiding M N).hom.f =
      decode p (matrix p r) M.A N.A ≫ (N.a ⊗ₘ M.a) := by
  rw [matrix,formula]
  rfl

end CatLib.HopfDouble.Braided.Coefficient
