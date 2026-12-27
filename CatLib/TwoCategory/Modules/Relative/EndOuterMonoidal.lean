/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:07:05 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.EndOuterCrossing
public import CatLib.TwoCategory.Modules.Relative.EndOuterTensor

/-! # Monoidality of the outer comparison

On a pure tensor the tensorator of the central functor uses the inverse
interchange followed by the two action associators.

See Kong–Zheng, *The center functor is fully faithful*, §3, and
quantum-topology R964 (4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteBimoduleCategory
open CategoryTheory Category MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
attribute [local instance] monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 4096
universe u v

variable {k : Type*} [Field k] {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k D] [FiniteMultitensorCategory k E]
    {M : FiniteBimoduleCategory.{u,v} k C D} {N : FiniteBimoduleCategory.{u,v} k D E}
    {P : FiniteBimoduleCategory.{u,v} k C E}
    (T : BimoduleTensorProduct.{v,u} k C D E M.carrier N.carrier P.carrier)

local notation "U" => mopFunctor M.endCat ⋙ M.toRightExact
local notation "V" => mopFunctor N.endCat ⋙ N.toRightExact
local notation "J" => endTensor T
local notation "B" => T.tensor.obj.toFunctor
local notation "S" => T.toRelativeDeligneTensorProduct
local notation "K" => mopFunctor P.endCat ⋙ P.toRightExact
local notation "b" m:max n:max => (B).obj (m,n)
local notation "R" A:max Y:max => MonoidalRightAction.actionRight A Y
local notation "L" Z:max => (M.centerLeft.obj Z).1
local notation "H" Z:max => (N.centerRight.obj Z).1
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

open Functor.Monoidal Functor.LaxMonoidal

theorem eval_tensorHom (p : P.carrier) {F F' G G' : P.endCat} (f : F ⟶ F') (g : G ⟶ G') :
    (P.eval p).map (f ⊗ₘ g) = (P.eval ((P.eval p).obj G)).map f ≫
      (P.underlying.obj F').map ((P.eval p).map g) := rfl

local notation "c" Y:max Z:max => (μ (CenterOpposite.functor E) Y Z).f.unmop
local notation "j" Y:max Z:max m:max => ((αᵣ m Z.1 Y.1).inv ≫ m ⊴ᵣ (c Y Z))

theorem eval_left_tensor (X W : Center C) (m : M.carrier) :
    (M.eval m).map (μ (M.centerLeft ⋙ Center.forget M.endCat) X W) =
      (αₗ X.1 W.1 m).inv := by
  rw [comp_μ, (M.eval m).map_comp]
  change 𝟙 _ ≫ _ = _
  rw [id_comp]
  exact M.centerLeft_tensor X W m

theorem eval_right_tensor (Y Z : Center E) (n : N.carrier) :
    (N.eval n).map (μ (N.centerRight ⋙ Center.forget N.endCat) Y Z) = (j Y Z n) := by
  rw [comp_μ, (N.eval n).map_comp]
  change 𝟙 _ ≫ _ = _
  rw [id_comp]
  unfold centerRight
  rw [comp_μ]
  rfl

theorem eval_central_tensor (X W : Center C) (Y Z : Center E) (p : P.carrier) :
    (P.eval p).map (μ (P.centerPair ⋙ Center.forget P.endCat) (X,Y) (W,Z)) =
      X.1 ⊴ₗ δₗ (R P.carrier Y.1) W.1 (p ⊙ᵣ Z.1) ≫
        X.1 ⊴ₗ W.1 ⊴ₗ (j Y Z p) ≫ (αₗ X.1 W.1 (p ⊙ᵣ (Y.1 ⊗ Z.1))).inv := by
  rw [comp_μ, (P.eval p).map_comp]
  change 𝟙 _ ≫ _ = _
  rw [id_comp]
  unfold centerPair
  rw [comp_μ, (Center.forget P.endCat).map_comp, (P.eval p).map_comp]
  change (P.eval p).map (tensorμ (P.centerLeft.obj X) (P.centerRight.obj Y)
      (P.centerLeft.obj W) (P.centerRight.obj Z)).f ≫
    (P.eval p).map ((μ P.centerLeft X W).f ⊗ₘ (μ P.centerRight Y Z).f) = _
  simp only [tensorμ, Center.comp_f, (P.eval p).map_comp]
  have w (a b₀ d : Center P.endCat) : (P.eval p).map (α_ a b₀ d).hom.f = 𝟙 _ := rfl
  have v (a b₀ d : Center P.endCat) : (P.eval p).map (α_ a b₀ d).inv.f = 𝟙 _ := by
    have h := (((Center.forget P.endCat) ⋙ P.eval p).mapIso (α_ a b₀ d)).inv_hom_id
    change _ ≫ (P.eval p).map (α_ a b₀ d).hom.f = _ at h
    erw [w, comp_id] at h
    exact h
  have w' (a b₀ d : Center P.endCat) :
      (P.eval p).map (P.centerLeft.obj X ◁ (α_ a b₀ d).hom).f = X.1 ⊴ₗ 𝟙 _ := rfl
  have v' (a b₀ d : Center P.endCat) :
      (P.eval p).map (P.centerLeft.obj X ◁ (α_ a b₀ d).inv).f = X.1 ⊴ₗ 𝟙 _ := by
    change X.1 ⊴ₗ (P.eval p).map (α_ a b₀ d).inv.f = _
    rw [v]
    rfl
  have wc : (P.eval p).map (P.centerLeft.obj X ◁
      (β_ (P.centerRight.obj Y) (P.centerLeft.obj W)).hom ▷ P.centerRight.obj Z).f =
      X.1 ⊴ₗ δₗ (R P.carrier Y.1) W.1 (p ⊙ᵣ Z.1) := rfl
  rw [w, v, w', v', wc]
  simp only [actionHomRight_id, id_comp, comp_id, eval_tensorHom]
  have e := actionAssocIso_inv_naturality (𝟙 X.1) (𝟙 W.1) (j Y Z p)
  simp only [id_actionHom, id_tensorHom_id] at e
  erw [comp_id (X.1 ⊴ₗ δₗ (R P.carrier Y.1) W.1 (p ⊙ᵣ Z.1)), id_comp, e]
  refine congrArg (_ ≫ ·) ?_
  change (μ P.centerLeft X W).f.f.unmop.hom.hom.app _ ≫ _ = _
  rw [centerLeft_tensor]
  unfold centerRight
  rw [comp_μ]
  rfl

local notation "L₀" => M.centerLeft ⋙ Center.forget M.endCat
local notation "H₀" => N.centerRight ⋙ Center.forget N.endCat

instance outerComparison_monoidal : NatTrans.IsMonoidal (outerComparison T).hom := by
  apply isMonoidal_of_tensor
  rintro ⟨X,Y⟩ ⟨W,Z⟩
  apply end_ext_on_pairs T
  intro m n
  let d := P.underlying.obj ((P.centerPair.obj (X,Y)).1)
  let u := (P.eval (b m n)).map (outerIso T W Z).hom
  let l := P.underlying.map (outerIso T X Y).hom
  let i := (outerFrame T W.1 Z.1 m n).hom
  let t := (endTensorApp T (L W) (H Z) m n).hom
  apply (cancel_mono (outerFrame T (X.1 ⊗ W.1) (Y.1 ⊗ Z.1) m n).hom).mp
  rw [comp_μ ((L₀).prod (H₀)) (J)]
  simp only [(P.eval _).map_comp, assoc]
  erw [outerIso_app T (X ⊗ W) (Y ⊗ Z) m n, endMap_pure T (μ (L₀) X W) (μ (H₀) Y Z),
    endTensor_tensor_app_assoc T (L X,H Y) (L W,H Z) m n,
    eval_left_tensor, eval_right_tensor, eval_tensorHom, eval_central_tensor X W Y Z]
  rw [assoc, assoc (X.1 ⊴ₗ _), assoc (X.1 ⊴ₗ _)]
  erw [outerFrame_tensor T X.1 W.1 Z.1 Y.1 _ (c Y Z) m n]
  have h : d.map u ≫ d.map i = d.map t := by
    rw [← d.map_comp, outerIso_app]
  erw [reassoc_of% h, ← reassoc_of% l.naturality t, outerIso_app_assoc T X Y]

end CatLib.FiniteBimoduleCategory
