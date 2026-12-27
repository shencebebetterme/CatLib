/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:04:19 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.EndOuter
public import CatLib.TwoCategory.Modules.Relative.EndBalanceTensor

/-! # Outer central translations and the exterior tensor

Descend the two lineators along the relative product and identify their
composite with the action of the two outer centers.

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
local notation "W" => T.tensor.obj
local notation "K" => mopFunctor P.endCat ⋙ P.toRightExact
local notation "b" m:max n:max => (B).obj (m,n)
local notation "R" A:max Y:max => MonoidalRightAction.actionRight A Y
local notation "L" Z:max => (M.centerLeft.obj Z).1
local notation "H" Z:max => (N.centerRight.obj Z).1
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

open Functor.Monoidal Functor.LaxMonoidal

variable (X : Center C) (Y : Center E)
local notation "p" => (K).obj (P.centerRight.obj Y).1 ≫ (K).obj (P.centerLeft.obj X).1
local notation "d" => tensorMapSquare T T ((U).obj (L X)) ((V).obj (H Y))
local notation "j" => tensorMap T T ((U).obj (L X)) ((V).obj (H Y))

def outerLift : (j) ≅ (p) :=
  (d).comparison (outerSquare T X Y) (TensorSquare.tensorMap_balanced _ _ _ _)
    (outerSquare_balanced T X Y)

/-- Comparison of the two realizations of the outer action. -/
def outerIso : (J).obj (L X, H Y) ≅ (P.centerPair.obj (X,Y)).1 :=
  P.liftEndIso ((rightExactBimoduleFunctor k C E P.carrier P.carrier).ι.mapIso
    (outerLift T X Y ≪≫ (μIso P.functional (P.centerLeft.obj X).1 (P.centerRight.obj Y).1).unmop))

/-- The pure comparison uses the right lineator followed by the left one. -/
def outerFrame (x : C) (y : E) (m : M.carrier) (n : N.carrier) :
    x ⊙ₗ ((b m n) ⊙ᵣ y) ≅ (b (x ⊙ₗ m) (n ⊙ᵣ y)) :=
  (actionLeft P.carrier x).mapIso (T.outer.rightIso m n y) ≪≫ T.outer.leftIso x m (n ⊙ᵣ y)

@[reassoc] theorem outerIso_app (m : M.carrier) (n : N.carrier) :
    (P.eval (b m n)).map (outerIso T X Y).hom ≫ (outerFrame T X.1 Y.1 m n).hom =
      (endTensorApp T (L X) (H Y) m n).hom := by
  change ((outerLift T X Y).hom.hom.hom.app (b m n) ≫
    (μ P.functional (P.centerLeft.obj X).1 (P.centerRight.obj Y).1).unmop.hom.hom.app (b m n)) ≫ _ = _
  erw [functional_tensor, comp_id]
  exact (d).comparison_hom_app (outerSquare T X Y)
    (TensorSquare.tensorMap_balanced _ _ _ _) (outerSquare_balanced T X Y) m n

@[reassoc] theorem outerFrame_natural {x x' : C} {y y' : E} (f : x ⟶ x') (g : y ⟶ y')
    (m : M.carrier) (n : N.carrier) :
    f ⊵ₗ ((b m n) ⊙ᵣ y) ≫ x' ⊴ₗ ((b m n) ⊴ᵣ g) ≫ (outerFrame T x' y' m n).hom =
      (outerFrame T x y m n).hom ≫ (B).map ((f ⊵ₗ m) ×ₘ (n ⊴ᵣ g)) := by
  let := T.outer.leftLinear (n ⊙ᵣ y)
  let := T.outer.rightLinear m
  have l : f ⊵ₗ (b m (n ⊙ᵣ y)) ≫ (T.outer.leftIso x' m (n ⊙ᵣ y)).hom =
      (T.outer.leftIso x m (n ⊙ᵣ y)).hom ≫ ((W).first (n ⊙ᵣ y)).map (f ⊵ₗ m) :=
    μₗ_naturality_left ((W).first (n ⊙ᵣ y)) f m
  have r : (b m n) ⊴ᵣ g ≫ (T.outer.rightIso m n y').hom =
      (T.outer.rightIso m n y).hom ≫ ((W).second m).map (n ⊴ᵣ g) :=
    Functor.LaxRightLinear.μᵣ_naturality_right ((W).second m) n g
  change _ ≫ _ ≫ x' ⊴ₗ (T.outer.rightIso m n y').hom ≫ _ =
    (x ⊴ₗ (T.outer.rightIso m n y).hom ≫ _) ≫ _
  erw [← actionHomRight_comp_assoc, r, actionHomRight_comp, assoc, ← action_exchange_assoc,
    T.outer.left_naturality, reassoc_of% l, assoc]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
  change (B).map ((f ⊵ₗ m) ×ₘ 𝟙 _) ≫ (B).map (𝟙 _ ×ₘ (n ⊴ᵣ g)) = _
  rw [← (B).map_comp, prod_comp, comp_id, id_comp]

local notation "L₀" => M.centerLeft ⋙ Center.forget M.endCat
local notation "H₀" => N.centerRight ⋙ Center.forget N.endCat
local notation "A" => (L₀).prod (H₀) ⋙ (J)
local notation "A'" => P.centerPair ⋙ Center.forget P.endCat

/-- Exterior tensor carries the two outside actions to the central action
on the relative tensor product. -/
def outerComparison : (A) ≅ (A') := by
  refine NatIso.ofComponents (fun t => outerIso T t.1 t.2) ?_
  rintro ⟨x,y⟩ ⟨x',y'⟩ ⟨f,g⟩
  apply end_ext_on_pairs T
  intro m n
  apply (cancel_mono (outerFrame T x'.1 y'.1 m n).hom).mp
  simp only [(P.eval _).map_comp, assoc]
  erw [outerIso_app T x' y', endMap_pure T ((L₀).map f) ((H₀).map g)]
  change _ = _ ≫ (f.f ⊵ₗ ((b m n) ⊙ᵣ y.1) ≫ x'.1 ⊴ₗ ((b m n) ⊴ᵣ g.f)) ≫ _
  rw [assoc (f.f ⊵ₗ ((b m n) ⊙ᵣ y.1))]
  erw [outerFrame_natural T f.f g.f m n, outerIso_app_assoc T x y]
  rfl

end CatLib.FiniteBimoduleCategory
