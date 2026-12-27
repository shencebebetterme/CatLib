/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:16:27 +08:00
-/
module

public import CatLib.FusionCategory.Morita.BimoduleRelativeCenter
public import CatLib.TensorCategory.Module.BimoduleEndofunctor

/-!
# Composition and tensor product in the bimodule relative center

The product in the module dual is composition in functional order.
The relative crossing of `T ∘ S` is the product of the two relative
crossings. Hence `Fun_{C-D}(M,M)ᴹᵒᵖ ≃⊗ Z_R(C*_M)`.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
  endofunctorMonoidalCategory linearModule

variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [MultifusionCategory k C] [MultifusionCategory k D] (M : FiniteSemisimpleBimoduleCategory k C D)
local notation "P" => M.carrier
local notation "R" => M.rightActionDual
local notation "A" => DualModuleCategory C P k
local notation "B" => BimoduleFunctor C D P P

/-- The relative center functor in functional composition order. -/
def bimoduleCenter : Bᴹᵒᵖ ⥤ RelativeCenter R :=
  (unmopEquiv B).functor ⋙ M.toRelativeCenter

instance : M.bimoduleCenter.IsEquivalence := by unfold bimoduleCenter; infer_instance

/-- The identity functor is the unit with its trivial crossing. -/
def bimoduleCenterUnit : 𝟙_ (RelativeCenter R) ≅ M.bimoduleCenter.obj (𝟙_ (Bᴹᵒᵖ)) := by
  refine RelativeCenter.isoMk (Iso.refl _) fun Y => ?_
  simp only [Iso.refl_hom, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
  apply Quiver.Hom.unmop_inj
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  ext m
  change 𝟙 _ = 𝟙 _ ≫ 𝟙 _
  simp

/-- Crossing `T ∘ S` with `R_Y` first uses the crossing of `S` and then
the crossing of `T`. -/
def bimoduleCenterTensor (T S : Bᴹᵒᵖ) :
    M.bimoduleCenter.obj T ⊗ M.bimoduleCenter.obj S ≅ M.bimoduleCenter.obj (T ⊗ S) := by
  refine RelativeCenter.isoMk (Iso.refl _) fun Y => ?_
  simp only [Iso.refl_hom, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
  apply Quiver.Hom.unmop_inj
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  ext m
  change T.unmop.toFunctor.map (δₗ S.unmop.toFunctor Y m) ≫
      δₗ T.unmop.toFunctor Y (S.unmop.toFunctor.obj m) =
    𝟙 _ ≫ T.unmop.toFunctor.map (δₗ S.unmop.toFunctor Y m) ≫ 𝟙 _ ≫
      δₗ T.unmop.toFunctor Y (S.unmop.toFunctor.obj m) ≫ 𝟙 _
  simp

instance : M.bimoduleCenter.Monoidal := by
  refine Functor.CoreMonoidal.toMonoidal {
    εIso := M.bimoduleCenterUnit
    μIso := M.bimoduleCenterTensor
    μIso_hom_natural_left := ?_
    μIso_hom_natural_right := ?_
    associativity := ?_
    left_unitality := ?_
    right_unitality := ?_ }
  all_goals
    intros
    apply RelativeCenter.Hom.ext
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
  · change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
    rw [Category.id_comp, Category.comp_id]
    rfl
  · change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
    rw [Category.id_comp, Category.comp_id]
    rfl
  · rename_i X Y Z
    change 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ X.unmop.toFunctor.map (𝟙 _) ≫ 𝟙 _
    simp
  · change 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
    simp
  · rename_i X
    change 𝟙 _ = X.unmop.toFunctor.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _
    simp

end CatLib.FiniteSemisimpleBimoduleCategory
