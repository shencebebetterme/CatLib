/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-20 00:03:54 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.RegularPartner
public import CatLib.TensorCategory.Module.BlockMoritaDualTensor

/-! # The regular dual of a reversed category -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence.DualModel
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory DualModuleCategory MonoidalOpposite ShortComplex
open RightExactModuleFunctor
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
universe l u v w
attribute [local instance] Abelian.hasFiniteBiproducts regularLinearModuleCategory
attribute [local instance] endofunctorMonoidalCategory
open scoped CategoryTheory.Prod
open scoped MonoidalRightAction
open Functor.LeftLinear Functor.LaxLeftLinear
open RelativeSequence.ExteriorRight
attribute [local instance] reverseAbelian
set_option backward.isDefEq.respectTransparency false
attribute [local instance] FiniteTensorCategory.reverseTensor

variable (k : Type v) [Field k] (C : Type*) [Category.{v} C] [FiniteTensorCategory k C]

/-- C itself is a model of the regular dual of its tensor reverse. -/
def oppositeEndpoint : DualModel k Cᴹᵒᵖ Cᴹᵒᵖ C := by
  let H := (mopMopEquivalence C).symm
  let V := ModuleFunctor.regularDualEquivalence k Cᴹᵒᵖ
  let F := H.functor ⋙ V.functor
  let : H.functor.Monoidal := (inferInstance : (mopMopEquivalence C).inverse.Monoidal)
  let : V.functor.Monoidal :=
    (inferInstance : (ModuleFunctor.regularDualEquivalence k Cᴹᵒᵖ).functor.Monoidal)
  let : F.Additive := by
    constructor
    intro X Y f g
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    change m ◁ (f.mop + g.mop) = m ◁ f.mop + m ◁ g.mop
    simp
  refine ⟨H.trans V,(inferInstance : F.Monoidal),(inferInstance : F.Additive),?_⟩
  constructor
  intro X Y f r
  apply Quiver.Hom.unmop_inj
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  ext m
  change m ◁ (r • f.mop) = r • (m ◁ f.mop)
  simp

end CatLib.RelativeSequence.DualModel
