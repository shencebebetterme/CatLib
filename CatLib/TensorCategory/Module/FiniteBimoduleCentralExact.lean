/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:12:29 +08:00
-/
module

public import CatLib.TensorCategory.Module.FiniteBimoduleCentralPair
public import CatLib.FusionCategory.Center.Abelian

/-! # Right exactness of the central pair

Evaluate the central translations on each module object. The two
resulting functors are just the orbit functors following the
corresponding forgetful functor from the center. In particular this
argument needs no rigidity for the endofunctor category.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
attribute [local instance] DualModuleCategory.abelian RelativeCenter.imageLeftDual
  RelativeCenter.imageRightDual finiteEnd monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
universe u v w z
variable {k : Type*} [Field k] {C : Type u} {D : Type v} [Category.{w} C] [Category.{w} D]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k D]
    (M : FiniteBimoduleCategory.{z,w} k C D)

local notation "B" => M.endCat
local notation "A" => DualModuleCategory C M.carrier k

local instance (X : B) : PreservesFiniteColimits (tensorLeft X) :=
  (M.endTensor_rightExact X).1
local instance (X : B) : PreservesFiniteColimits (tensorRight X) :=
  (M.endTensor_rightExact X).2

local instance (J : Type) [SmallCategory J] [FinCategory J] :
    CreatesColimitsOfShape J (Center.forget B) := Center.TensorColimits.createsShape

local instance : HasFiniteColimits (Center B) := ⟨fun _ _ _ => Center.TensorColimits.hasShape⟩

local instance (Z : Center B) : PreservesFiniteColimits (tensorLeft Z) :=
  ⟨fun _ _ _ => Center.TensorColimits.left Z⟩
local instance (Z : Center B) : PreservesFiniteColimits (tensorRight Z) :=
  ⟨fun _ _ _ => Center.TensorColimits.right Z⟩

private theorem rightExact_of_evaluation {J : Type*} [Category* J] [Abelian J]
    (G : J ⥤ Center B) [G.Additive]
    (h : ∀ m : M.carrier, PreservesFiniteColimits
      (((G ⋙ Center.forget B) ⋙ RelativeCenter.forget M.rightActionDual) ⋙ actionRight A m)) :
    PreservesFiniteColimits G := by
  let F := (G ⋙ Center.forget B) ⋙ RelativeCenter.forget M.rightActionDual
  have hc : ∀ {X Y : J} (f : X ⟶ Y), PreservesColimit (parallelPair f 0) F :=
    fun f => DualModuleCategory.preservesCokernels_of_evaluation F h f
  let : PreservesFiniteColimits F := Functor.preservesFiniteColimits_of_preservesCokernels F
  let : PreservesFiniteColimits (G ⋙ Center.forget B) :=
    preservesFiniteColimits_of_reflects_of_preserves _ (RelativeCenter.forget M.rightActionDual)
  let : ReflectsFiniteColimits (Center.forget B) := { reflects := fun _ _ _ => inferInstance }
  exact preservesFiniteColimits_of_reflects_of_preserves _ (Center.forget B)

instance : M.centerLeft.Additive where
  map_add {X Y f g} := by
    apply Center.ext
    apply RelativeCenter.Hom.ext
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    let : (actionRight C m).Additive := rightExactFunctor_le_additiveFunctor _ _ _ (M.leftAt m).1
    exact (actionRight C m).map_add (f := f.f) (g := g.f)

instance : M.centerLeft.Linear k where
  map_smul {X Y} f c := by
    apply Center.ext
    apply RelativeCenter.Hom.ext
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    exact (actionRight C m).map_smul c f.f

instance : M.centerRight.Additive where
  map_add {X Y f g} := by
    apply Center.ext
    apply RelativeCenter.Hom.ext
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    let F := MonoidalRightAction.actionLeft D m
    let : F.Additive := rightExactFunctor_le_additiveFunctor _ _ _ (M.rightAt m).1
    exact F.map_add (f := f.f) (g := g.f)

instance : M.centerRight.Linear k where
  map_smul {X Y} f c := by
    apply Center.ext
    apply RelativeCenter.Hom.ext
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    let F := MonoidalRightAction.actionLeft D m
    let : F.Linear k := (M.rightAt m).2
    exact F.map_smul c f.f

instance : PreservesFiniteColimits M.centerLeft := by
  apply M.rightExact_of_evaluation
  intro m
  exact comp_preservesFiniteColimits (Center.forget C) (actionRight C m)

instance : PreservesFiniteColimits M.centerRight := by
  apply M.rightExact_of_evaluation
  intro m
  let : PreservesFiniteColimits (MonoidalRightAction.actionLeft D m) := (M.rightAt m).1
  exact comp_preservesFiniteColimits (Center.forget D) (MonoidalRightAction.actionLeft D m)

/-- The central action is linear and right exact in the left input. -/
theorem centerPair_left (Y : Center D) :
    IsRightExactLinear k (Prod.sectL _ Y ⋙ M.centerPair) := by
  let i : M.centerLeft ⋙ tensorRight (M.centerRight.obj Y) ≅ Prod.sectL _ Y ⋙ M.centerPair :=
    NatIso.ofComponents (fun _ => Iso.refl _) (by
      intro X W f
      change _ ≫ 𝟙 _ = 𝟙 _ ≫ (M.centerLeft.map f ⊗ₘ M.centerRight.map (𝟙 Y))
      rw [Category.comp_id, Category.id_comp, CategoryTheory.Functor.map_id, tensorHom_id]
      rfl)
  exact IsRightExactLinear.of_iso i ⟨inferInstance, inferInstance, inferInstance⟩

/-- The central action is linear and right exact in the right input. -/
theorem centerPair_right (X : Center C) :
    IsRightExactLinear k (Prod.sectR X _ ⋙ M.centerPair) := by
  let i : M.centerRight ⋙ tensorLeft (M.centerLeft.obj X) ≅ Prod.sectR X _ ⋙ M.centerPair :=
    NatIso.ofComponents (fun _ => Iso.refl _) (by
      intro Y W f
      change _ ≫ 𝟙 _ = 𝟙 _ ≫ (M.centerLeft.map (𝟙 X) ⊗ₘ M.centerRight.map f)
      rw [Category.comp_id, Category.id_comp, CategoryTheory.Functor.map_id, id_tensorHom]
      rfl)
  exact IsRightExactLinear.of_iso i ⟨inferInstance, inferInstance, inferInstance⟩

end CatLib.FiniteBimoduleCategory
