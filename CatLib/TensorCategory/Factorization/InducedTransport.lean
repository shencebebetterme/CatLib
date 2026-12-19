/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 23:02:45 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.InducedModel
public import CatLib.TensorCategory.Module.FreeModelTransport
public import CatLib.TensorCategory.RelativeSequence.TranslationTransport
public import CatLib.TensorCategory.RelativeSequence.DualTransport

public import CatLib.TensorCategory.Module.ModuleImageLinear

/-! # Transport of the induced action across Deligne models -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteFactorization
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
open RelativeSequence IdentityLineator
variable {k : Type v} [Field k] {A C M Q : Type*} {W : Type (v+1)}
    [Category.{v} A] [Category.{v} C] [Category.{v} M]
    [Category.{v} Q] [Category.{v} W]
    [FiniteTensorCategory k A] [FiniteTensorCategory k C] [FiniteTensorCategory k Q]
    [Abelian M] [Linear k M] [Abelian W] [Linear k W]
    [MonoidalLeftAction A M]
    (X : Diagram k C A) (c : DualModel k C C Q)
    (S : DeligneTensorProduct.{v,v+1} k Q M W)
set_option quotPrecheck false
local notation "J" => slice S
local notation "K" => firstFactor c ⋙ X.second

variable [IsAlgClosed k] [FiniteAbelianCategory k W]
    {Y : Type (v+1)} [Category.{v} Y] [Abelian Y] [Linear k Y]
    [MonoidalLeftAction X.middle Y] [LinearModuleCategory X.middle Y k]
    (U : DeligneTensorProduct.{v,v+1} k Q M Y)
    (I : M ⥤ Y)
    (x : letI := RestrictAction.action X.first Y; I.LeftLinear A)
    (w : slice U ≅ I)
    (p : letI := RestrictAction.action (firstFactor c ⋙ X.second) Y
         FreeModulePresentation.pair Qᴹᵒᵖ I ≅ ((unmopFunctor Q).prod (𝟭 M)) ⋙ U.tensor.obj)

omit [IsAlgClosed k] in
include x w p in
/-- Move a marked action to a prescribed model of Q ⊠ M. -/
theorem Induced.ofProduct (t : TransitiveAction X.middle Y) : Nonempty (Induced X c S) := by
  let e := S.comparison U
  let : e.functor.Linear k := (S.lift U.tensor).property.2
  let := LinearAction.along X.middle e
  let := LinearAction.linearAlong X.middle e k
  let E : ModuleEquivalence X.middle W Y :=
    { toFunctor := e.functor, linear := LinearAction.alongLinear X.middle e }
  let v : (J) ⋙ E.toFunctor ≅ I :=
    Functor.isoWhiskerLeft (Prod.sectR (𝟙_ Q) M) (S.comparisonTensorIso U) ≪≫ w
  refine ⟨{ action := inferInstance, linear := inferInstance
            transitive := DualModel.move_transitive E.inverse t
            marking := ?_, pair := ?_ }⟩
  · let := RestrictAction.action X.first W
    let := RestrictAction.action X.first Y
    let L : ModuleFunctor A M Y := { toFunctor := I, linear := x }
    let P := L.comp (RestrictAction.restrict X.first E.inverse.toModuleFunctor)
    let u : P.toFunctor ≅ (J) :=
      Functor.isoWhiskerRight v.symm E.inverse.toFunctor ≪≫
        Functor.isoWhiskerLeft (J) E.toFunctor.asEquivalence.unitIso.symm
    exact ModuleFunctor.transportLinear A u
  · let := RestrictAction.action (K) W
    let := RestrictAction.action (K) Y
    let : E.toFunctor.LeftLinear Qᴹᵒᵖ := (RestrictAction.restrict (K) E.toModuleFunctor).linear
    let ff := (CategoryTheory.Functor.FullyFaithful.ofFullyFaithful E.toFunctor).whiskeringRight (Qᴹᵒᵖ × M)
    exact ff.preimageIso (FreeModulePresentation.transportPair Qᴹᵒᵖ (J) I E.toFunctor v ≪≫ p ≪≫
      Functor.isoWhiskerLeft ((unmopFunctor Q).prod (𝟭 M)) (S.comparisonTensorIso U).symm)

open RightModules tensorByBimodule
attribute [local instance] Bimodule.linearModuleCategory
variable [FiniteAbelianCategory k M] [LinearModuleCategory A M k]

/-- The induced model exists over any algebraically closed field.
Use an internal algebra for M and transport the result along the
comparison of Deligne products. -/
theorem Diagram.induced (ta : TransitiveAction A M) : Nonempty (Induced X c S) := by
  obtain ⟨R,⟨F⟩⟩ := ModuleInternalHom.exists_moduleEquivalence_of_finite (C := A) (M := M) k
  let := RightModules.finiteAbelian_of_preservesFiniteColimits k (X.first.mapMon.obj R).X
  let := Bimodule.linearModuleCategory k (X.first.mapMon.obj R)
  let := Bimodule.linearModuleCategory k R
  let h := X.exact.reverse
  let V := h.inducedProduct X.second X.first R c F
  let P := F.toFunctor ⋙ laxImage X.first R
  have tb := h.module_transitive R (DualModel.move_transitive F ta)
  let := RestrictAction.action X.first (RightModules (X.first.mapMon.obj R).X)
  let G : ModuleFunctor A (RightModules R.X) (RightModules (X.first.mapMon.obj R).X) :=
    { toFunctor := laxImage X.first R, linear := imageLinear X.first R }
  exact Induced.ofProduct X c S V P (F.toModuleFunctor.comp G).linear
    (inducedSlice X.second X.first R c h F) (regularPair X.second X.first R c h F) tb

end CatLib.FiniteFactorization
