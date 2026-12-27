/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:39:21 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.EndTensorExact


/-! # Evaluating the exterior tensorator

The monoidal comparison with ordinary bimodule functors computes
the tensorator on pure tensors.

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
open Functor.LaxMonoidal

private theorem reverseProd_tensor {A B₀ : Type*} [Category* A] [Category* B₀]
    [MonoidalCategory A] [MonoidalCategory B₀] (X Y : Aᴹᵒᵖ × B₀ᴹᵒᵖ) :
    μ (reverseProd A B₀) X Y = 𝟙 _ := rfl

theorem functional_tensor (X Y : M.endCat) (m : M.carrier) :
    (μ M.functional X Y).unmop.hom.hom.app m = 𝟙 _ := by
  unfold functional
  rw [comp_μ]
  let Z := X.1.unmop.obj.toFunctor.obj (Y.1.unmop.obj.toFunctor.obj m)
  change (𝟙 Z ≫ 𝟙 Z ≫ 𝟙 Z) ≫ 𝟙 Z = 𝟙 Z
  rw [id_comp, id_comp, id_comp]

local notation "R" => M.functional.prod N.functional ⋙ reverseProd _ _ ⋙ reversedFunctor (endProduct T)
local notation "K" => (U).prod (V)
local notation "A" => (forgetRight M M).prod (forgetLeft N N)
local notation "b" m:max n:max => (B).obj (m,n)

theorem endTensor_tensor (F G : M.endCat × N.endCat) (p : P.carrier) :
    (P.eval p).map (μ (J) F G) =
      (μ (endProduct T) ((K).obj G) ((K).obj F)).hom.hom.app p ≫
        ((endProduct T).map ((μ M.functional F.1 G.1).unmop ×ₘ
          (μ N.functional F.2 G.2).unmop)).hom.hom.app p := by
  have h := NatTrans.IsMonoidal.tensor (τ := (endTensorComparison T).hom) F G
  change (μ P.functional ((J).obj F) ((J).obj G) ≫ P.functional.map (μ (J) F G)) ≫ 𝟙 _ =
    (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ (R) F G at h
  rw [comp_id, id_tensorHom_id, id_comp, comp_μ, comp_μ, reverseProd_tensor,
    CategoryTheory.Functor.map_id, comp_id] at h
  have w := congrArg (fun f => f.unmop.hom.hom.app p) h
  change (μ P.functional ((J).obj F) ((J).obj G)).unmop.hom.hom.app p ≫
      (P.eval p).map (μ (J) F G) = _ at w
  rw [functional_tensor, id_comp] at w
  exact w

@[reassoc] theorem endTensor_tensor_app (F G : M.endCat × N.endCat)
    (m : M.carrier) (n : N.carrier) :
    (P.eval (b m n)).map (μ (J) F G) ≫
        (endTensorApp T (F.1 ⊗ G.1) (F.2 ⊗ G.2) m n).hom =
      (P.underlying.obj ((J).obj F)).map (endTensorApp T G.1 G.2 m n).hom ≫
        (endTensorApp T F.1 F.2 ((M.eval m).obj G.1) ((N.eval n).obj G.2)).hom := by
  let a := (μ M.functional F.1 G.1).unmop ×ₘ (μ N.functional F.2 G.2).unmop
  have w := (S).endMap_id_app ((A).map a) m n rfl rfl
    (functional_tensor F.1 G.1 m) (functional_tensor F.2 G.2 n)
  rw [endTensor_tensor, assoc]
  erw [w]
  change _ ≫ _ ≫ (B).map (𝟙 _) = _
  rw [(B).map_id, comp_id]
  exact (S).endTensor_app ((A).obj ((K).obj G)) ((A).obj ((K).obj F)) m n


end CatLib.FiniteBimoduleCategory
