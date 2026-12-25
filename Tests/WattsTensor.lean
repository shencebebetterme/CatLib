/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 15:06:21 +08:00
-/
import papers.P1960_Watts_AdditiveFunctors.Main

/-! # Watts's tensor criterion over two arbitrary rings -/

noncomputable section
open CatLib
open CategoryTheory Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

universe u
variable {R S : Type u} [Ring R] [Ring S]
open Watts ModuleEilenbergWatts

-- The reverse implication takes no additivity or limit assumptions.
example {C : Type*} [Category.{u} C] [Abelian C] (F : ModuleCat.{u} R ⥤ C)
    (T : TensorPresentation (regular R) F) : PreservesColimits F := by
  have := (tensorAdjunction T).isLeftAdjoint
  infer_instance

-- Construct the isomorphism, including the formula at each element.
example (F : ModuleCat.{u} R ⥤ ModuleCat.{u} S) [F.Additive] [PreservesFiniteColimits F]
    [∀ J : Type u, PreservesColimitsOfShape (Discrete J) F] :
    ∃ e : F ≅ Watts.tensor (F.obj (regular R)) (rightAction F), ∀ (X : ModuleCat.{u} R) (x : X),
      F.map (element x) ≫ e.hom.app X = pureTensor (F.obj (regular R)) (rightAction F) X x :=
  ⟨tensorIso F,tensorIso_pure F⟩

-- Tensor by any right R-object in S-modules. Its pure tensors detect zero maps.
example (B : ModuleCat.{u} S) (ρ : R →+* (End B)ᵐᵒᵖ) (X : ModuleCat.{u} R)
    (Y : ModuleCat.{u} S) (g : (Watts.tensor B ρ).obj X ⟶ Y)
    (h : ∀ x : X, pureTensor B ρ X x ≫ g = 0) : g = 0 := by
  apply tensor_ext B ρ
  intro x
  rw [h,comp_zero]

#print axioms TensorPresentation.universal
#print axioms ModuleEilenbergWatts.existsUnique_desc
#print axioms ModuleEilenbergWatts.ofRightExact
#print axioms FiniteEilenbergWatts.finite_eilenbergWatts
#print axioms Watts.rmul_mul
#print axioms Watts.rmul_element
#print axioms Watts.rightAction
#print axioms Watts.tensorAction
#print axioms Watts.transpose_apply
#print axioms Watts.transpose_bijective
#print axioms Watts.tensorAdjunction
#print axioms Watts.tensorAdjunction_apply
#print axioms Watts.Cocontinuous
#print axioms Watts.Cocontinuous.additive
#print axioms Watts.left_iff
#print axioms Watts.tensor_iff
#print axioms Watts.tensor
#print axioms Watts.tensorHom
#print axioms Watts.tensor_cocontinuous
#print axioms Watts.tensorComparison
#print axioms Watts.exists_tensor_iff
#print axioms Watts.tensorIso
#print axioms Watts.pureTensor
#print axioms Watts.balanced
#print axioms Watts.natural
#print axioms Watts.tensorIso_pure
#print axioms Watts.tensorHom_apply
#print axioms Watts.tensor_ext
#print axioms Watts.universal
#print axioms Watts.regularIso
#print axioms Watts.regularIso_comm
