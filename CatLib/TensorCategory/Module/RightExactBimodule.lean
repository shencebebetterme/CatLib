/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:57:29 +08:00
-/
module

/-
The right exact bimodule functor predicate and full subcategory below
originally appeared in CatLib.TwoCategory.Modules.Relative.Basic.
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
-/

public import CatLib.TensorCategory.Module.FiniteBimoduleCategory
public import CatLib.TensorCategory.Module.BimoduleRelativeTensor
public import CatLib.TensorCategory.Module.BimoduleFunctorLinear

/-! # Bimodule endofunctors and the right exact relative center

The relative center in the module dual sits fully faithfully inside the
relative center of all left module endofunctors. Its essential image
consists of the right exact linear ones. Restrict the unrestricted
comparison with bimodule endofunctors along this inclusion.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite Limits
attribute [local instance] endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 3600

section
open MonoidalCategory
variable (k : Type*) [Field k] (C D M N : Type*) [Category* C] [Category* D]
    [Category* M] [Category* N] [MonoidalCategory C] [MonoidalCategory D]
    [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory C D M]
    [MonoidalLeftAction C N] [MonoidalRightAction D N] [BimoduleCategory C D N]
    [Abelian M] [Abelian N] [Linear k M] [Linear k N]

/-- Right exactness and linearity of the underlying bimodule functor. -/
def rightExactBimoduleFunctor : ObjectProperty (BimoduleFunctor C D M N) :=
  fun F => rightExactLinear k M N F.toFunctor

/-- The hom category with all bimodule transformations between right exact
linear bimodule functors. -/
abbrev RightExactBimoduleFunctor := (rightExactBimoduleFunctor k C D M N).FullSubcategory


instance : (rightExactBimoduleFunctor k C D M M).IsMonoidal where
  prop_unit := ⟨inferInstanceAs (PreservesFiniteColimits (𝟭 M)), inferInstanceAs ((𝟭 M).Linear k)⟩
  prop_tensor _ _ hF hG := rightExactLinear_comp k M hF hG

end

namespace FiniteBimoduleCategory
variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k D]
    (M : FiniteBimoduleCategory k C D)
local notation "P" => M.carrier
local notation "R" => BimoduleFunctor.reversedTranslations C D P
local notation "B" => BimoduleFunctor C D P P

/-- Forget only the right exactness predicate in a crossing. -/
def forgetRexCrossing (Z : M.endCat) :
    RelativeHalfBraiding R (mop Z.1.unmop.obj) where
  β Y := (((rightExactModuleFunctor C P P k).ι).mapIso (Z.2.β Y).unmop).mop
  naturality f := by
    apply Quiver.Hom.unmop_inj
    exact congrArg (fun a => a.unmop.hom) (Z.2.naturality f)
  monoidal Y W := by
    apply Quiver.Hom.unmop_inj
    exact congrArg (fun a => a.unmop.hom) (Z.2.monoidal Y W)

/-- The matching functor on relative centers. -/
def forgetRex : M.endCat ⥤ RelativeCenter R where
  obj Z := ⟨mop Z.1.unmop.obj, M.forgetRexCrossing Z⟩
  map f := ⟨f.f.unmop.hom.mop, fun Y => Quiver.Hom.unmop_inj
    (congrArg (fun a => a.unmop.hom) (f.comm Y))⟩

instance : M.forgetRex.Faithful where
  map_injective h := RelativeCenter.Hom.ext (Quiver.Hom.unmop_inj
    (ObjectProperty.hom_ext _ (congrArg (fun f => f.f.unmop) h)))

instance : M.forgetRex.Full where
  map_surjective f := by
    refine ⟨⟨(ObjectProperty.homMk f.f.unmop).mop, fun Y => ?_⟩, rfl⟩
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    exact congrArg (fun a => a.unmop) (f.comm Y)

instance : M.forgetRex.Monoidal := by
  refine Functor.CoreMonoidal.toMonoidal {
    εIso := Iso.refl _
    μIso := fun _ _ => Iso.refl _
    μIso_hom_natural_left := ?_
    μIso_hom_natural_right := ?_
    associativity := ?_
    left_unitality := ?_
    right_unitality := ?_ }
  all_goals
    intros
    simp only [Iso.refl_hom, Category.id_comp, Category.comp_id, whiskerLeft_id, id_whiskerRight]
    rfl

/-- The inverse image of a right exact endofunctor under the unrestricted comparison. -/
def liftBimodule (T : B) (h : rightExactLinear k P P T.toFunctor) : M.endCat := by
  let z := BimoduleFunctor.relativeCrossing C D P T
  refine ⟨mop ⟨T.toModuleFunctor, h⟩, {
    β := fun Y => (ObjectProperty.isoMk _ (z.β Y).unmop).mop
    naturality := fun f => ?_
    monoidal := fun X Y => ?_ }⟩
  · apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    exact congrArg (fun a => a.unmop) (z.naturality f)
  · apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    exact congrArg (fun a => a.unmop) (z.monoidal X Y)

open scoped MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction

/-- Bimodule transformations are precisely the maps preserving the crossing. -/
def liftBimoduleMap {S T : B} {hS : rightExactLinear k P P S.toFunctor}
    {hT : rightExactLinear k P P T.toFunctor} (a : S ⟶ T) :
    M.liftBimodule S hS ⟶ M.liftBimodule T hT :=
  ⟨(ObjectProperty.homMk a.asLeft).mop, fun Y => by
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    change a.hom.app _ ≫ δₗ T.toFunctor Y m =
      δₗ S.toFunctor Y m ≫ Y ⊴ₗ a.hom.app m
    apply (cancel_epi (μₗ S.toFunctor Y m)).mp
    rw [μₗ_comp_δₗ_assoc, ← Category.assoc, a.right, Category.assoc, μₗ_comp_δₗ, Category.comp_id]⟩

/-- The full embedding into actual bimodule functors. -/
def endEmbedding : M.endCat ⥤ Bᴹᵒᵖ :=
  M.forgetRex ⋙ BimoduleFunctor.fromRelativeCenter C D P

instance : M.endEmbedding.Faithful := by unfold endEmbedding; infer_instance
instance : M.endEmbedding.Full := by unfold endEmbedding; infer_instance
instance : M.endEmbedding.Monoidal := by unfold endEmbedding; infer_instance

/-- Reverse tensor order on the source to use diagrammatic composition. -/
def diagrammaticEmbedding : M.endCatᴹᵒᵖ ⥤ B :=
  reversedFunctor M.endEmbedding ⋙ (mopMopEquivalence B).functor

instance : M.diagrammaticEmbedding.Monoidal := by unfold diagrammaticEmbedding; infer_instance
instance : M.diagrammaticEmbedding.Faithful where
  map_injective h := Quiver.Hom.unmop_inj (M.endEmbedding.map_injective (Quiver.Hom.unmop_inj h))
instance : M.diagrammaticEmbedding.Full where
  map_surjective f := ⟨(M.endEmbedding.preimage f.mop).mop, congrArg (fun a => a.unmop)
    (M.endEmbedding.map_preimage f.mop)⟩

/-- Comparison with the full category of right exact linear bimodule endofunctors. -/
def toRightExact : M.endCatᴹᵒᵖ ⥤ RightExactBimoduleFunctor k C D P P :=
  (rightExactBimoduleFunctor k C D P P).lift M.diagrammaticEmbedding
    (fun Z => Z.unmop.1.unmop.property)

instance : M.toRightExact.Monoidal :=
  monoidalLift (rightExactBimoduleFunctor k C D P P) M.diagrammaticEmbedding
    (fun Z => Z.unmop.1.unmop.property)

instance : M.toRightExact.IsEquivalence where
  faithful := by unfold toRightExact; infer_instance
  full := by unfold toRightExact; infer_instance
  essSurj := ⟨fun T => ⟨mop (M.liftBimodule T.obj T.property), ⟨Iso.refl T⟩⟩⟩

instance : M.toRightExact.Additive where
  map_add := by intros; rfl

instance : M.toRightExact.Linear k where
  map_smul := by intros; rfl

end FiniteBimoduleCategory
end CatLib
