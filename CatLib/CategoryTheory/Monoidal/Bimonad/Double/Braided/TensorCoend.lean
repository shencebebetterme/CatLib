/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 18:07:22 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Braided.RightAction
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Braided.Product

/-! # Centralizing right multiplication by an object -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
open BraidedCategory
set_option maxHeartbeats 550000
namespace Braided
open Bimonad
variable (p : Universal (𝟭 C) (𝟭 C)) (A : C) [RightRigidCategory C]

def regroup (N : C) : 𝟭 C ⋙ tensorRight (A ⊗ N) ≅ tensorRight A ⋙ tensorRight N :=
  NatIso.ofComponents (fun Y => (α_ Y A N).symm) (fun f => associator_inv_naturality_left f _ _)

def tensorCoend : Universal (𝟭 C) (tensorRight A) where
  obj := Aᘁ ⊗ p.obj
  part := p.part.post (tensorLeftHomEquiv p.obj A (Aᘁ) _ (𝟙 _)) ≫ (regroup A _).hom
  bij N := by
    let e := (tensorLeftHomEquiv p.obj A (Aᘁ) N).trans
      ((p.equiv (A ⊗ N)).trans (regroup A N).homToEquiv)
    suffices Family.post (N := N) (p.part.post (tensorLeftHomEquiv p.obj A (Aᘁ) _ (𝟙 _)) ≫
        (regroup A _).hom) = e by rw [this]; exact e.bijective
    funext f
    ext Y
    change ((p.part.app Y ≫ Y ◁ tensorLeftHomEquiv p.obj A (Aᘁ) _ (𝟙 _)) ≫ (α_ _ _ _).inv) ≫
      (Y ⊗ A) ◁ f = (p.part.app Y ≫ Y ◁ tensorLeftHomEquiv p.obj A (Aᘁ) _ f) ≫ (α_ _ _ _).inv
    have h := tensorLeftHomEquiv_naturality (Y := A) (Y' := Aᘁ) (𝟙 _) f
    rw [id_comp] at h
    rw [h,whiskerLeft_comp,assoc,assoc,assoc,assoc,associator_inv_naturality_right]

theorem tensor_coaction (Y : C) :
    (tensorCoend p A).part.app Y =
      p.part.app Y ≫ Y ◁ ((λ_ p.obj).inv ≫ η_ A (Aᘁ) ▷ p.obj ≫ (α_ _ _ _).hom) ≫
        (α_ Y A (Aᘁ ⊗ p.obj)).inv := by
  change (p.part.app Y ≫ Y ◁ tensorLeftHomEquiv p.obj A (Aᘁ) _ (𝟙 _)) ≫ (α_ _ _ _).inv = _
  simp [tensorLeftHomEquiv]

variable [BraidedCategory C]

def tensorCentralizer : Centralizer (tensorRight A) := right (tensorCoend p A)

theorem tensor_family (X Y : C) :
    (tensorCentralizer p A X).part.app Y =
      X ◁ ((tensorCoend p A).part.app Y) ≫ (α_ X (Y ⊗ A) _).inv ≫
        (β_ X (Y ⊗ A)).hom ▷ (Aᘁ ⊗ p.obj) ≫ (α_ _ _ _).hom :=
  right_part _ _ _

omit [BraidedCategory C] in
theorem tensor_coefficient (Y : C) :
    (tensorLeftHomEquiv Y (Y ⊗ A) (Aᘁ ⊗ Yᘁ) (Aᘁ ⊗ p.obj)).symm
      ((tensorCoend p A).part.app Y) = (α_ _ _ _).hom ≫ (Aᘁ : C) ◁ p.part.coeff Y := by
  apply (tensorLeftHomEquiv Y (Y ⊗ A) (Aᘁ ⊗ Yᘁ) (Aᘁ ⊗ p.obj)).injective
  rw [Equiv.apply_symm_apply,tensor_coaction]
  have t : tensorLeftHomEquiv Y Y (Yᘁ) p.obj (p.part.coeff Y) = p.part.app Y :=
    (tensorLeftHomEquiv Y Y (Yᘁ) p.obj).apply_symm_apply _
  rw [← t]
  dsimp only [tensorLeftHomEquiv,Equiv.coe_fn_mk]
  erw [ExactPairing.tensor_coevaluation,assoc,assoc,assoc,← whiskerLeft_comp_assoc,
    ← assoc (p.part.coeff _),leftUnitor_inv_naturality,assoc (λ_ _).inv,whisker_exchange_assoc]
  monoidal

end Braided
end CatLib.HopfDouble
