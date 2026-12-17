/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 15:42:09 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ParityCoherence

/-! # Duality and the odd trace in the exchange corner -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Exchange.Pair
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

variable {k A : Type*} [CommRing k] [Category* A] [Preadditive A] [Linear k A]
    [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
    {D : Cut k A}
local notation "L" => LinearTensorProduct k A A
local notation "P" => Pair D

open LinearTensorProduct

instance {X Y : P} (e : X ≅ Y) : IsIso (hom e.hom) :=
  ⟨⟨hom e.inv, congrArg hom e.hom_inv_id, congrArg hom e.inv_hom_id⟩⟩

theorem inv_left (X : P) :
    hom (λ_ X).inv = (λ_ X.val).inv ≫ D.u.r ▷ X.val := by
  apply (cancel_epi (hom (λ_ X).hom)).mp
  rw [← hom_comp,Iso.hom_inv_id,hom_id,hom_unit_left,Category.assoc,Iso.hom_inv_id_assoc,
    ← comp_whiskerRight,D.u.retract,id_whiskerRight]
  rfl

theorem inv_right₀ {x : L} {hx : D.allowed false x} :
    hom (ρ_ (⟨false,x,hx⟩ : P)).inv = (ρ_ x).inv ≫ x ◁ D.u.r := by
  apply (cancel_epi (hom (ρ_ (⟨false,x,hx⟩ : P)).hom)).mp
  rw [← hom_comp,Iso.hom_inv_id,hom_id,hom_ρ₀,Category.assoc,Iso.hom_inv_id_assoc,
    ← whiskerLeft_comp,D.u.retract,whiskerLeft_id]
  rfl

theorem inv_right₁ {x : L} {hx : D.allowed true x} :
    hom (ρ_ (⟨true,x,hx⟩ : P)).inv = (ρ_ x).inv ≫ x ◁ swap.map D.u.r := by
  apply (cancel_epi (hom (ρ_ (⟨true,x,hx⟩ : P)).hom)).mp
  erw [← hom_comp,Iso.hom_inv_id,hom_id,hom_ρ₁,Category.assoc,Iso.hom_inv_id_assoc,
    ← whiskerLeft_comp, ← Functor.map_comp,D.u.retract,CategoryTheory.Functor.map_id,whiskerLeft_id]
  rfl

@[instance_reducible] def evenPairing {x y : L} (hx : D.allowed false x) (hy : D.allowed false y)
    (a : ExactPairing x y) :
    ExactPairing (⟨false,x,hx⟩ : P) (⟨false,y,hy⟩ : P) where
  coevaluation' := lift rfl (D.u.i ≫ a.coevaluation')
  evaluation' := lift rfl (a.evaluation' ≫ D.u.r)
  coevaluation_evaluation' := by
    apply ext
    rw [hom_comp,hom_comp,hom_comp,hom_ρ₀,inv_left,hom_left,hom_right]
    change y ◁ (D.u.i ≫ a.coevaluation') ≫ (α_ _ _ _).inv ≫ (a.evaluation' ≫ D.u.r) ▷ y =
      _ ≫ (λ_ y).inv ≫ D.u.r ▷ y
    rw [whiskerLeft_comp,comp_whiskerRight]
    simp only [Category.assoc, reassoc_of% a.coevaluation_evaluation']
  evaluation_coevaluation' := by
    apply ext
    rw [hom_comp,hom_comp,hom_comp,hom_unit_left,inv_right₀,hom_left,hom_right]
    change (D.u.i ≫ a.coevaluation') ▷ x ≫ (α_ _ _ _).hom ≫ x ◁ (a.evaluation' ≫ D.u.r) =
      (D.u.i ▷ x ≫ (λ_ x).hom) ≫ _
    rw [whiskerLeft_comp,comp_whiskerRight]
    simp only [Category.assoc, reassoc_of% a.evaluation_coevaluation']

/-- In odd degree the second cup-cap equation is read in the opposite order. -/
@[instance_reducible] def oddPairing {x y : L} (hx : D.allowed true x) (hy : D.allowed true y)
    (a : ExactPairing x (swap.obj y)) :
    ExactPairing (⟨true,x,hx⟩ : P) (⟨true,y,hy⟩ : P) where
  coevaluation' := lift rfl (D.u.i ≫ a.coevaluation')
  evaluation' := lift rfl (swap.map a.evaluation' ≫ D.u.r)
  coevaluation_evaluation' := by
    apply ext
    rw [hom_comp,hom_comp,hom_comp,hom_ρ₁,inv_left,hom_left,hom_right]
    change y ◁ swap.map (D.u.i ≫ a.coevaluation') ≫ (α_ y (swap.obj x) y).inv ≫
      (swap.map a.evaluation' ≫ D.u.r) ▷ y =
      (y ◁ swap.map D.u.i ≫ (ρ_ y).hom) ≫ (λ_ y).inv ≫ D.u.r ▷ y
    have e := congrArg (fun f => swap.map f) a.coevaluation_evaluation'
    erw [Functor.map_comp,Functor.map_comp,Functor.map_comp,← id_tensorHom,← tensorHom_id,
      swap_tensor,swap_tensor,CategoryTheory.Functor.map_id,
      id_tensorHom,tensorHom_id] at e
    change y ◁ swap.map a.coevaluation' ≫ (α_ y (swap.obj x) y).inv ≫ swap.map a.evaluation' ▷ y =
      (ρ_ y).hom ≫ (λ_ y).inv at e
    erw [Functor.map_comp,whiskerLeft_comp,comp_whiskerRight]
    simp only [Category.assoc, reassoc_of% e]
  evaluation_coevaluation' := by
    apply ext
    rw [hom_comp,hom_comp,hom_comp,hom_unit_left,inv_right₁,hom_left,hom_right]
    change (D.u.i ≫ a.coevaluation') ▷ x ≫ (α_ x (swap.obj y) x).hom ≫
      x ◁ swap.map (swap.map a.evaluation' ≫ D.u.r) = (D.u.i ▷ x ≫ (λ_ x).hom) ≫ _
    erw [Functor.map_comp,swap_swap,whiskerLeft_comp,comp_whiskerRight]
    simp only [Category.assoc, reassoc_of% a.evaluation_coevaluation']
    rfl

/-- The right dual acts on a pair of opposite supports in reverse order.
Both duality directions use the same object, so no pivot is required. -/
@[instance_reducible] def rigid [RigidCategory A]
    (rev : ∀ X : A, ExactPairing (Xᘁ : A) X)
    (closed : ∀ (g : Bool) (x : L), D.allowed g x → D.allowed g ((act g).obj (xᘁ : L))) :
    RigidCategory P where
  rightDual X := by
    obtain ⟨g,x,hx⟩ := X
    cases g
    · exact { rightDual := _, exact := evenPairing hx (closed false x hx) (HasRightDual.exact (X := x)) }
    · exact { rightDual := _, exact := oddPairing hx (closed true x hx) (HasRightDual.exact (X := x)) }
  leftDual X := by
    obtain ⟨g,x,hx⟩ := X
    letI (a : A) : ExactPairing (aᘁ : A) a := rev a
    cases g
    · exact { leftDual := _, exact := evenPairing (closed false x hx) hx (pairDuality (xᘁ : L) x) }
    · exact { leftDual := _, exact := oddPairing (closed true x hx) hx (pairDuality ((swap.obj x)ᘁ : L) (swap.obj x)) }

end CatLib.Frobenius.Exchange.Pair
