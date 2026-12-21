/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 09:53:06 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.InducedTransport
public import CatLib.TensorCategory.Module.TransitiveGenerator

/-! # Transport the generating family with its marking -/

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

variable [FiniteAbelianCategory k W]
    {Y : Type*} [Category* Y] [Abelian Y] [Linear k Y]
    [MonoidalLeftAction X.middle Y] [LinearModuleCategory X.middle Y k]
    (I : M ⥤ Y)
    (x : letI := RestrictAction.action X.first Y; I.LeftLinear A)
    (e : W ≌ Y) [e.functor.Linear k]
    (p : letI := RestrictAction.action (firstFactor c ⋙ X.second) Y
         FreeModulePresentation.pair Qᴹᵒᵖ I ≅ ((unmopFunctor Q).prod (𝟭 M)) ⋙ S.tensor.obj ⋙ e.functor)

omit [MonoidalLeftAction A M] [FiniteAbelianCategory k W] [Abelian Y] [Linear k Y]
    [LinearModuleCategory X.middle Y k] [Functor.Linear k e.functor] in
include p in
theorem Induced.sliceAlong :
    Nonempty ((J) ⋙ e.functor ≅ I) := by
  let := RestrictAction.action (K) Y
  refine ⟨(Functor.isoWhiskerLeft (Prod.sectR (𝟙_ Qᴹᵒᵖ) M) p).symm ≪≫
    NatIso.ofComponents (fun m => λₗ[Qᴹᵒᵖ] (I.obj m)) ?_⟩
  intro m n f
  change (𝟙 (𝟙_ Qᴹᵒᵖ) ⊙ₗₘ I.map f) ≫ _ = _
  rw [id_actionHom]
  exact (actionUnitIso_hom_naturality _).symm

include p x in
/-- An equivalence realizing the exterior pairs transports the action.
The resulting module equivalence identifies the marked slices as
module functors. -/
theorem Induced.along (t : TransitiveAction X.middle Y) :
    ∃ y : Induced X c S,
      letI := y.action
      ∃ E : ModuleEquivalence X.middle W Y,
        letI := RestrictAction.action X.first W
        letI := RestrictAction.action X.first Y
        let J' : ModuleFunctor A M W := { toFunctor := J, linear := y.marking }
        let I' : ModuleFunctor A M Y := { toFunctor := I, linear := x }
        Nonempty (J'.comp (RestrictAction.restrict X.first E.toModuleFunctor) ≅ I') := by
  obtain ⟨v⟩ := Induced.sliceAlong X c S I e p
  let := LinearAction.along X.middle e
  let := LinearAction.linearAlong X.middle e k
  let E : ModuleEquivalence X.middle W Y :=
    { toFunctor := e.functor, linear := LinearAction.alongLinear X.middle e }
  have h : letI := RestrictAction.action (K) W
      Nonempty (FreeModulePresentation.pair Qᴹᵒᵖ (J) ≅
        ((unmopFunctor Q).prod (𝟭 M)) ⋙ S.tensor.obj) := by
    let := RestrictAction.action (K) W
    let := RestrictAction.action (K) Y
    let : E.toFunctor.LeftLinear Qᴹᵒᵖ := (RestrictAction.restrict (K) E.toModuleFunctor).linear
    let ff := (CategoryTheory.Functor.FullyFaithful.ofFullyFaithful E.toFunctor).whiskeringRight (Qᴹᵒᵖ × M)
    exact ⟨ff.preimageIso (FreeModulePresentation.transportPair Qᴹᵒᵖ (J) I E.toFunctor v ≪≫ p)⟩
  let := RestrictAction.action X.first W
  let := RestrictAction.action X.first Y
  let F : ModuleEquivalence A W Y := {
    toModuleFunctor := RestrictAction.restrict X.first E.toModuleFunctor
    isEquivalence := inferInstanceAs E.toFunctor.IsEquivalence }
  let I' : ModuleFunctor A M Y := { toFunctor := I, linear := x }
  let := F.isEquivalence
  let P := I'.comp F.inverse.toModuleFunctor
  let u : P.toFunctor ≅ (J) :=
    Functor.isoWhiskerRight v.symm F.inverse.toFunctor ≪≫
      Functor.isoWhiskerLeft (J) F.toFunctor.asEquivalence.unitIso.symm
  let J' : ModuleFunctor A M W := { toFunctor := J, linear := ModuleFunctor.transportLinear A u }
  let := J'.linear
  let a : P.toFunctor ≅ J'.toFunctor := u
  have g : IsModuleNatTrans A a.hom := by
    intro X m
    change _ = X ⊴ₗ u.hom.app m ≫ X ⊴ₗ u.inv.app m ≫
      μₗ P.toFunctor X m ≫ u.hom.app (X ⊙ₗ m)
    rw [← actionHomRight_comp_assoc,Iso.hom_inv_id_app,actionHomRight_id,Category.id_comp]
  let b : P ≅ J' := ModuleFunctor.isoMk a g (g.inv a)
  let y : Induced X c S := {
    action := LinearAction.along X.middle e
    linear := LinearAction.linearAlong X.middle e k
    transitive := TransitiveAction.transport E.inverse t
    marking := J'.linear
    pair := h.some }
  exact ⟨y,E,⟨(F.toModuleFunctor.postcompose M).mapIso b.symm ≪≫
    ModuleFunctor.cancelTarget _ _ F.counitIso I'⟩⟩

end CatLib.FiniteFactorization
