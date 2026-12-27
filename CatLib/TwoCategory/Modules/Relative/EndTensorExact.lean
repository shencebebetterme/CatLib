/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:32:16 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.EndTensor
public import CatLib.TensorCategory.Module.FiniteBimoduleEvaluation
public import CatLib.TensorCategory.Module.RelativeDeligneCover

/-! # Right exactness of the exterior endofunctor product

Each object of a relative tensor product is a cokernel of pure tensors.
On pure tensors the two parameter actions are evaluation followed by an
exterior product, so right exactness descends without semisimplicity.

See Kong–Zheng, *The center functor is fully faithful*, §3, and
quantum-topology R964 (4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open scoped CategoryTheory.Prod
attribute [local instance] DualModuleCategory.abelian RelativeCenter.imageLeftDual
  RelativeCenter.imageRightDual finiteEnd monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 4096
universe u v

section
variable {k : Type*} [Field k] {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k D] [FiniteMultitensorCategory k E]
    {M : FiniteBimoduleCategory.{u,v} k C D} {N : FiniteBimoduleCategory.{u,v} k D E}
    {P : FiniteBimoduleCategory.{u,v} k C E}
    (T : BimoduleTensorProduct.{v,u} k C D E M.carrier N.carrier P.carrier)

local notation "U" => mopFunctor M.endCat ⋙ M.toRightExact
local notation "V" => mopFunctor N.endCat ⋙ N.toRightExact
local notation "J" => endTensor T
local notation "B" => T.tensor.obj.toFunctor

/-- Evaluation of the tensor product on a pure tensor. -/
def endTensorApp (F : M.endCat) (G : N.endCat) (m : M.carrier) (n : N.carrier) :
    (P.underlying.obj ((J).obj (F,G))).obj ((B).obj (m,n)) ≅
      (B).obj ((M.eval m).obj F, (N.eval n).obj G) :=
  (tensorMapSquare T T ((U).obj F) ((V).obj G)).app m n

@[reassoc] theorem endTensorMap_app {F F' : M.endCat} {G G' : N.endCat}
    (a : F ⟶ F') (b : G ⟶ G') (m : M.carrier) (n : N.carrier) :
    (P.underlying.map ((J).map (a ×ₘ b))).app ((B).obj (m,n)) ≫ (endTensorApp T F' G' m n).hom =
      (endTensorApp T F G m n).hom ≫ (B).map ((M.eval m).map a ×ₘ (N.eval n).map b) :=
  tensorMap₂_app T T ((U).map a) ((V).map b) m n

end

variable {k : Type*} [Field k] {C D E : Type v} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k D] [FiniteMultitensorCategory k E]
    {M : FiniteBimoduleCategory.{v,v} k C D} {N : FiniteBimoduleCategory.{v,v} k D E}
    {P : FiniteBimoduleCategory.{v,v} k C E}
    (T : BimoduleTensorProduct.{v,v} k C D E M.carrier N.carrier P.carrier)

local notation "J" => endTensor T
local notation "S" => T.toRelativeDeligneTensorProduct
local notation "B" => T.tensor.obj.toFunctor

theorem endTensor_right (F : M.endCat) : IsRightExactLinear k (Prod.sectR F _ ⋙ J) := by
  apply P.rightExactLinear_of_evaluation
  intro p
  apply (rightExactLinear_iff k).mp
  refine (S).exactAt_of_pure ((Prod.sectR F _ ⋙ J) ⋙ P.underlying)
    (fun X => P.underlying_rightExact _) (fun m n => N.eval n ⋙
      (Prod.sectR ((M.eval m).obj F) _ ⋙ B)) (fun m n =>
        rightExactLinear_comp k _ (N.eval_rightExact n) (T.tensor.property.2 _))
    (fun X m n => endTensorApp T F X m n) ?_ p
  intro X Y a m n
  have h := endTensorMap_app T (𝟙 F) a m n
  rw [(M.eval m).map_id] at h
  exact h

theorem endTensor_left (G : N.endCat) : IsRightExactLinear k (Prod.sectL _ G ⋙ J) := by
  apply P.rightExactLinear_of_evaluation
  intro p
  apply (rightExactLinear_iff k).mp
  refine (S).exactAt_of_pure ((Prod.sectL _ G ⋙ J) ⋙ P.underlying)
    (fun X => P.underlying_rightExact _) (fun m n => M.eval m ⋙
      (Prod.sectL _ ((N.eval n).obj G) ⋙ B)) (fun m n =>
        rightExactLinear_comp k _ (M.eval_rightExact m) (T.tensor.property.1 _))
    (fun X m n => endTensorApp T X G m n) ?_ p
  intro X Y a m n
  have h := endTensorMap_app T a (𝟙 G) m n
  rw [(N.eval n).map_id] at h
  exact h

/-- The canonical tensor of right exact bimodule endofunctors is separately
right exact and linear. -/
theorem endTensor_bilinear : rightExactBilinear k M.endCat N.endCat P.endCat (J) :=
  ⟨fun G => (rightExactLinear_iff k).mpr (endTensor_left T G),
   fun F => (rightExactLinear_iff k).mpr (endTensor_right T F)⟩

end CatLib.FiniteBimoduleCategory
