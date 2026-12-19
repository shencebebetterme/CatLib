/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:47:56 +08:00
-/
module

public import CatLib.TensorCategory.Module.BalancedSubstitution
public import CatLib.TensorCategory.ScalarFunctors
public import CatLib.TensorCategory.Module.VectorRestriction
public import CatLib.TensorCategory.Module.BalancedChange
public import CatLib.TensorCategory.Module.RelativeDeligneRegular

/-! # Module functors as finite balanced scalar kernels -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteVectorDual
open CategoryTheory Limits MonoidalCategory Opposite
open scoped Classical CategoryTheory.Prod
set_option maxHeartbeats 650000
universe v
variable (k : Type v) [Field k] {C : Type*} [Category.{v} C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
variable {M : Type*} [Category.{v} M] [Abelian M] [Linear k M]
open BifunctorSubstitution
variable {A : Type*} [Category* A] [MonoidalCategory A] [MonoidalLeftAction A M]
    (i : A ⥤ C) [i.Monoidal]
open BalancedBifunctor
set_option backward.isDefEq.respectTransparency false

/-- The tensor pairing balanced along a monoidal functor. -/
def balancedKernel :
    letI := RestrictAction.right i C
    letI := RestrictAction.action i C
    BalancedBifunctor A C C (ModuleCat.{v} k) := by
  letI := RestrictAction.right i C
  letI := RestrictAction.action i C
  exact (changeBase i (regularTensor C C)).postcompose (probe k (𝟙_ C))

variable [FiniteAbelianCategory k C]
variable (M) in
/-- Module functors M → C are equivalent to finite balanced scalar
kernels on C × M for the actions restricted along i. -/
def moduleEquivalence :
    letI := RestrictAction.right i C
    letI := RestrictAction.action i C
    RightExactModuleFunctor A M C k ≌ (finiteBalancedValues k A C M).FullSubcategory := by
  letI := RestrictAction.right i C
  letI := RestrictAction.action i C
  let S := balancedKernel k i
  let : (family S.toFunctor).Full := family_full (C := C) k
  let : (family S.toFunctor).Faithful := family_faithful (C := C) k
  let L := (rightExactModuleFunctor A M C k).ι ⋙ S.substituteModule M
  let R := (rightExactBalanced A C M (ModuleCat.{v} k) k).lift L
    (fun F => kernel_exact k (C := C) (M := M) ⟨F.obj.toFunctor,F.property⟩)
  let J := (finiteBalancedValues k A C M).lift R
    (fun F b m => inferInstanceAs
      (FiniteDimensional k (Module.Dual k (b ⊗ F.obj.toFunctor.obj m ⟶ 𝟙_ C))))
  have ess : J.EssSurj := by
    constructor
    intro H
    obtain ⟨F,⟨e⟩⟩ := of_kernel k H.obj.obj.toFunctor H.obj.property H.property
    let G := S.liftModule H.obj.obj F.obj e
    exact ⟨⟨G,F.property⟩,⟨ObjectProperty.isoMk _ (ObjectProperty.isoMk _
      (S.liftModuleIso H.obj.obj F.obj e))⟩⟩
  let : J.IsEquivalence := {
    faithful := by unfold J R L; infer_instance
    full := by unfold J R L; infer_instance
    essSurj := ess }
  exact J.asEquivalence
end CatLib.FiniteVectorDual
