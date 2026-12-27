/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:53:08 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.EndCrossing
public import CatLib.TensorCategory.Module.BalancedTensor

/-! # Tensor compatibility of the balancing over the center

Whiskering the balancing by the exterior action in either argument is
compatible with composition. Test on each pure tensor and use the
half-braiding tensor rule on the two middle actions.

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

open Functor.LaxMonoidal
set_option maxHeartbeats 700000

theorem endBalance_tensor_left (F H : M.endCat) (Z : Center D) (G K : N.endCat) :
    (balancing T F Z G).hom ▷ (J).obj (H,K) ≫
        μ (J) (F,Z ⊙ₗ G) (H,K) =
      μ (J) (F ⊙ᵣ Z,G) (H,K) ≫
        (J).map (swapRight F Z H ×ₘ 𝟙 (G ⊗ K)) ≫
        (balancing T (F ⊗ H) Z (G ⊗ K)).hom ≫
        (J).map (𝟙 (F ⊗ H) ×ₘ (α_ (N.centerLeft.obj Z).1 G K).inv) := by
  apply end_ext_on_pairs T
  intro m n
  let a := (M.eval m).obj H
  let c := (N.eval n).obj K
  apply (cancel_mono (endTensorApp T (F ⊗ H) ((Z ⊙ₗ G) ⊗ K) m n).hom).mp
  simp only [(P.eval _).map_comp, assoc]
  erw [endMap_pure T (𝟙 (F ⊗ H)) (α_ (N.centerLeft.obj Z).1 G K).inv,
    endBalance_pure_assoc T (F ⊗ H) Z (G ⊗ K), endMap_pure_assoc T (swapRight F Z H) (𝟙 (G ⊗ K)),
    endTensor_tensor_app T (F,Z ⊙ₗ G) (H,K), endTensor_tensor_app_assoc T (F ⊙ᵣ Z,G) (H,K)]
  have w := (P.underlying.map (balancing T F Z G).hom).naturality (endTensorApp T H K m n).hom
  erw [← reassoc_of% w, endBalance_pure T F Z G a c]
  rw [(M.eval m).map_id, (N.eval n).map_id]
  have h : (N.eval n).map (α_ (N.centerLeft.obj Z).1 G K).inv = 𝟙 _ := rfl
  rw [h, ← (B).map_comp_assoc, prod_comp, swapRight_eval, comp_id]
  change _ = _ ≫ _ ≫ _ ≫ _ ≫ (B).map (𝟙 _)
  rw [(B).map_id, comp_id]
  rfl


@[reassoc] theorem endTensorApp_naturality (F : M.endCat) (G : N.endCat)
    {m m' : M.carrier} {n n' : N.carrier} (f : m ⟶ m') (g : n ⟶ n') :
    (P.underlying.obj ((J).obj (F,G))).map ((B).map (f ×ₘ g)) ≫ (endTensorApp T F G m' n').hom =
    (endTensorApp T F G m n).hom ≫
      (B).map ((M.underlying.obj F).map f ×ₘ (N.underlying.obj G).map g) :=
  (tensorMapSquare T T ((U).obj F) ((V).obj G)).naturality f g

theorem endBalance_tensor_right (F H : M.endCat) (Z : Center D) (G K : N.endCat) :
    (J).obj (F,G) ◁ (balancing T H Z K).hom ≫
        μ (J) (F,G) (H,Z ⊙ₗ K) =
      μ (J) (F,G) (H ⊙ᵣ Z,K) ≫
        (J).map ((α_ F H (M.centerRight.obj Z).1).inv ×ₘ 𝟙 (G ⊗ K)) ≫
        (balancing T (F ⊗ H) Z (G ⊗ K)).hom ≫
        (J).map (𝟙 (F ⊗ H) ×ₘ swapLeft G Z K) := by
  apply end_ext_on_pairs T
  intro m n
  let a := (M.eval m).obj H
  let c := (N.eval n).obj K
  let q := P.underlying.obj ((J).obj (F,G))
  apply (cancel_mono (endTensorApp T (F ⊗ H) (G ⊗ (Z ⊙ₗ K)) m n).hom).mp
  simp only [(P.eval _).map_comp, assoc]
  erw [endMap_pure T (𝟙 (F ⊗ H)) (swapLeft G Z K),
    endBalance_pure_assoc T (F ⊗ H) Z (G ⊗ K),
    endMap_pure_assoc T (α_ F H (M.centerRight.obj Z).1).inv (𝟙 (G ⊗ K)),
    endTensor_tensor_app T (F,G) (H,Z ⊙ₗ K), endTensor_tensor_app_assoc T (F,G) (H ⊙ᵣ Z,K)]
  change q.map ((P.eval (b m n)).map (balancing T H Z K).hom) ≫ q.map _ ≫ _ = _
  rw [← q.map_comp_assoc, endBalance_pure, q.map_comp, q.map_comp, assoc, assoc]
  erw [endTensor_balance T F G a Z.1 c, endTensorApp_naturality_assoc T F G
    (M.endRightIso m H Z).hom (𝟙 c)]
  rw [(M.eval m).map_id, (N.eval n).map_id, (N.underlying.obj G).map_id,
    swapLeft_eval, ← (B).map_comp_assoc, ← (B).map_comp_assoc]
  simp only [prod_comp, right_assoc_eval, id_comp]
  erw [id_comp (𝟙 ((N.eval c).obj G))]
  rfl

instance : (endBalanced T).toFunctor.Monoidal := inferInstanceAs (endTensor T).Monoidal

/-- The balancing on exterior endofunctors respects both tensor factors. -/
theorem endBalanced_compatible :
    BalancedBifunctor.TensorCompatible M.centerRight N.centerLeft (endBalanced T) :=
  ⟨endBalance_tensor_left T, endBalance_tensor_right T⟩

end CatLib.FiniteBimoduleCategory
