/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:52:32 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.EndBalanced

/-! # Crossing a middle translation through a tensor product

Evaluate the half-braiding of a middle translation on a composite
endofunctor. The tensor rule for half-braidings leaves just the
lineator of the factor past which the translation is moved.

See Kong–Zheng, *The center functor is fully faithful*, §3, and
quantum-topology R964 (4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteBimoduleCategory
open CategoryTheory Category MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
attribute [local instance] monoidalOppositeLeftAction endLeftAction endRightAction
  endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 420000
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
local notation "b" m:max n:max => (B).obj (m,n)
local notation "R" Z:max => (M.centerRight.obj Z).1
local notation "L" Z:max => (N.centerLeft.obj Z).1
open Functor.LaxLeftLinear

/-- Move the middle translation past the second endofunctor. -/
def swapRight (F : M.endCat) (Z : Center D) (G : M.endCat) :
    (F ⊙ᵣ Z) ⊗ G ⟶ (F ⊗ G) ⊙ᵣ Z :=
  (α_ F (R Z) G).hom ≫ F ◁ ((M.centerRight.obj Z).2.β G).hom ≫ (α_ F G (R Z)).inv

/-- Move the middle translation past the first endofunctor. -/
def swapLeft (F : N.endCat) (Z : Center D) (G : N.endCat) :
    Z ⊙ₗ (F ⊗ G) ⟶ F ⊗ (Z ⊙ₗ G) :=
  (α_ (L Z) F G).inv ≫ ((N.centerLeft.obj Z).2.β F).hom ▷ G ≫ (α_ F (L Z) G).hom

@[reassoc] theorem swapRight_eval (F : M.endCat) (Z : Center D) (G : M.endCat) (m : M.carrier) :
    (M.eval m).map (swapRight F Z G) ≫ (M.endRightIso m (F ⊗ G) Z).hom =
      (M.endRightIso ((M.eval m).obj G) F Z).hom := by
  change _ ≫ (M.eval m).map ((M.centerRight.obj Z).2.β (F ⊗ G)).inv = _
  rw [← (M.eval m).map_comp, swapRight, CenterOpposite.inv_halfBraiding_tensor]
  simp only [assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, Iso.hom_inv_id,
    whiskerLeft_id, id_comp, Iso.hom_inv_id_assoc]
  rw [(M.eval m).map_comp]
  change _ ≫ 𝟙 _ = _
  rw [comp_id]
  rfl

@[reassoc] theorem right_assoc_eval (F G : M.endCat) (Z : Center D) (m : M.carrier) :
    (M.eval m).map (α_ F G (R Z)).inv ≫ (M.endRightIso m (F ⊗ G) Z).hom =
      (M.underlying.obj F).map (M.endRightIso m G Z).hom ≫
      (M.endRightIso ((M.eval m).obj G) F Z).hom := by
  change _ ≫ (M.eval m).map ((M.centerRight.obj Z).2.β (F ⊗ G)).inv = _
  rw [← (M.eval m).map_comp, CenterOpposite.inv_halfBraiding_tensor, Iso.inv_hom_id_assoc]
  simp only [(M.eval m).map_comp]
  change _ ≫ 𝟙 _ ≫ _ ≫ 𝟙 _ = _
  rw [id_comp, comp_id]
  rfl

theorem swapLeft_eval (F : N.endCat) (Z : Center D) (G : N.endCat) (n : N.carrier) :
    (N.eval n).map (swapLeft F Z G) =
      μₗ (F.1.unmop.obj.toFunctor) Z.1 ((N.eval n).obj G) := by
  rw [swapLeft, (N.eval n).map_comp, (N.eval n).map_comp]
  change 𝟙 _ ≫ _ ≫ 𝟙 _ = _
  rw [id_comp, comp_id]
  rfl

@[reassoc] theorem endTensor_balance (F : M.endCat) (G : N.endCat)
    (m : M.carrier) (x : D) (n : N.carrier) :
    (P.underlying.obj ((J).obj (F,G))).map ((W).balance m x n).hom ≫
      (endTensorApp T F G m (x ⊙ₗ n)).hom =
    (endTensorApp T F G (m ⊙ᵣ x) n).hom ≫
      (B).map (Functor.OplaxLeftLinear.δₗ (M.endEmbedding.obj F).unmop.toFunctor (mop x) m ×ₘ
        𝟙 ((N.eval n).obj G)) ≫
      ((W).balance ((M.eval m).obj F) x ((N.eval n).obj G)).hom ≫
      (B).map (𝟙 ((M.eval m).obj F) ×ₘ μₗ (G.1.unmop.obj.toFunctor) x n) := by
  have h := ((S).mapModuleFunctorsIso (S)
    ((forgetRight M M).obj ((U).obj F)) ((forgetLeft N N).obj ((V).obj G))).hom.comm m x n
  rw [RelativeDeligneTensorProduct.mapExterior_balance] at h
  exact h

end CatLib.FiniteBimoduleCategory
