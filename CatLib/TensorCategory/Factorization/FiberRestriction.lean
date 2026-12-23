/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 10:04:45 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.LineOrbit
public import CatLib.TensorCategory.RelativeSequence.Ordinary.Factorization
public import CatLib.TensorCategory.RelativeSequence.MoritaDual
public import CatLib.TensorCategory.Module.ExactPairTensor

/-! # Restriction to a regular factor supplies a fiber on a Morita partner -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteFactorization
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction MonoidalOpposite
open scoped MonoidalLeftAction Classical CatLib.FiniteVectorSpaces
open FiniteTensorCategory RelativeSequence
attribute [local instance] Abelian.hasFiniteBiproducts regularLinearModuleCategory FiniteTensorCategory.reverseTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {A B C W : Type (u+1)}
    [Category.{u} A] [Category.{u} B] [Category.{u} C] [Category.{u} W]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    [Abelian W] [Linear k W] [FiniteAbelianCategory k W]
    {i : A ⥤ B} [i.Monoidal] [i.Additive] [IsTensorFunctor k i]
    {j : C ⥤ B} [j.Monoidal] [j.Additive] [IsTensorFunctor k j]

open DualModuleCategory
variable [MonoidalLeftAction B W] [LinearModuleCategory B W k]
    {E : Type (u+1)} [Category.{u} E] [FiniteTensorCategory k E]
    (b : DualModel k B W E) (ex : IsExactModuleAction B W)

omit [IsAlgClosed k] in
private theorem tensor_of_exact (k : Type u) [Field k] {X Y : Type (u+1)}
    [Category.{u} X] [Category.{u} Y] [FiniteTensorCategory k X] [FiniteTensorCategory k Y]
    (F : X ⥤ Y) [F.Monoidal] [F.Additive] [F.Linear k] [F.Faithful]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] : IsTensorFunctor k F where
  exactSeq _ h := h.map_of_exact F

include b ex in
/-- If W restricts to the regular A-module, restriction on module
endofunctors gives a tensor functor from the Morita partner to A. -/
theorem regular_restriction (i : A ⥤ B) [i.Monoidal] [i.Additive] [IsTensorFunctor k i]
    (h : letI := RestrictAction.action i W
         Nonempty (ModuleEquivalence A A W)) :
    ∃ (F : Eᴹᵒᵖ ⥤ A) (_ : F.Monoidal) (_ : F.Additive), IsTensorFunctor k F := by
  let := RestrictAction.action i W
  let := RestrictAction.linearOfTensorFunctor i W k
  obtain ⟨R⟩ := h
  have ta := DualModel.move_transitive R (regular_transitive (D := A) k)
  have ea := ModuleWeight.exact k ta
  let d := (TensorExactSequence.Ordinary.rightModel k A).move R
  let := finiteMultitensorOfExact k ex
  let := finiteMultitensorOfExact k ea
  let := dualTensorFunctor_isTensorFunctor k i W ex ea
  let : PreservesFiniteLimits (dualTensorFunctor k i W) :=
    (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono _).mpr
      fun S h => ⟨(IsTensorFunctor.exactSeq (F := dualTensorFunctor k i W) (k := k) S h).exact,
        (IsTensorFunctor.exactSeq (F := dualTensorFunctor k i W) (k := k) S h).mono_f⟩
  let : PreservesFiniteColimits (dualTensorFunctor k i W) :=
    (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi _).mpr
      fun S h => ⟨(IsTensorFunctor.exactSeq (F := dualTensorFunctor k i W) (k := k) S h).exact,
        (IsTensorFunctor.exactSeq (F := dualTensorFunctor k i W) (k := k) S h).epi_g⟩
  let := b.linear
  let := b.additive
  let := b.monoidal
  let := d.linear
  let := d.monoidal
  let := d.equiv.inverseMonoidal
  let := CategoryTheory.Equivalence.inverseLinear k d.equiv
  let := Functor.additive_of_preserves_binary_products d.equiv.inverse
  let G := b.equiv.functor ⋙ dualTensorFunctor k i W ⋙ d.equiv.inverse
  let : (mopMopEquivalence A).functor.Linear k := { map_smul _ _ := rfl }
  let := Functor.additive_of_preserves_binary_products (mopMopEquivalence A).functor
  let : (unmopFunctor E).IsEquivalence := inferInstanceAs (unmopEquiv E).functor.IsEquivalence
  let : (mopFunctor Aᴹᵒᵖ).IsEquivalence := inferInstanceAs (mopEquiv Aᴹᵒᵖ).functor.IsEquivalence
  let F := reversedFunctor G ⋙ (mopMopEquivalence A).functor
  let : F.Additive := by unfold F reversedFunctor G; infer_instance
  let : F.Linear k := by unfold F reversedFunctor G; infer_instance
  let : F.Faithful := by unfold F reversedFunctor G; infer_instance
  let : PreservesFiniteLimits F := by unfold F reversedFunctor G; infer_instance
  let : PreservesFiniteColimits F := by unfold F reversedFunctor G; infer_instance
  let : F.Monoidal := inferInstanceAs (reversedFunctor G ⋙ (mopMopEquivalence A).functor).Monoidal
  exact ⟨F,inferInstance,inferInstance,tensor_of_exact k F⟩

/-- Pull back a fiber functor along an exact tensor functor. -/
def pullFiber (F : B ⥤ A) [F.Monoidal] [F.Additive] [IsTensorFunctor k F]
    (P : FiniteFiberFunctor k A) : FiniteFiberFunctor k B where
  F := F ⋙ P.F
  fiber := by
    let := TensorFunctor.limits k (F := F)
    let := TensorFunctor.colimits k (F := F)
    let : PreservesFiniteLimits (ModuleCat.isFG k).ι :=
      inferInstanceAs (PreservesFiniteLimits (forget₂ (FGModuleCat.{u} k) (ModuleCat k)))
    let : PreservesFiniteColimits (ModuleCat.isFG k).ι :=
      inferInstanceAs (PreservesFiniteColimits (forget₂ (FGModuleCat.{u} k) (ModuleCat k)))
    exact ⟨inferInstance,inferInstance,inferInstance,inferInstance,fun X => (P.F.obj (F.obj X)).property⟩

end CatLib.FiniteFactorization
