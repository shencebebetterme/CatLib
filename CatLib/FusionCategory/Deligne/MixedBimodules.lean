/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 21:14:41 +08:00
-/
module

public import CatLib.FusionCategory.Deligne.PrescribedPartner
public import CatLib.TensorCategory.Module.SimpleAlgebraDual

/-! # Extension theorem for the module of mixed bimodules -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts Bimodule.linearModuleCategory
attribute [local instance] RightExactModuleFunctor.abelian
set_option maxRecDepth 4600
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false
universe v

variable (k : Type v) [Field k] [IsAlgClosed k] [CharZero k]
    {P K D : Type (v+1)} [Category.{v} P] [Category.{v} K] [Category.{v} D]
    [FusionCategory k P] [FusionCategory k K] [FusionCategory k D]
    (A B : Mon P)
local notation "R" => RightModules A.X
local notation "S" => RightModules B.X
local notation "U" => LeftActionModules (S) A.X
local notation "H" => RightExactModuleFunctor P (R) (S) k
local notation "E" => RightExactModuleFunctor.evaluate k A B

/-- The K-action on A-B bimodules is precomposition by A-A bimodules,
transported through evaluation at the regular module. The comparison with
D and this action are independent of the quotient and extension. -/
def MixedExtensions (r : MoritaDualEquivalence (C:=P) (D:=K) k (R)) (D : Type (v+1))
    [Category.{v} D] [FusionCategory k D] : Prop :=
  letI := RightModules.finiteAbelian_of_preservesFiniteColimits k A.X
  letI := RightModules.finiteAbelian_of_preservesFiniteColimits k B.X
  letI := RightExactModuleFunctor.finiteBimodules k A B
  letI := RestrictAction.action r.reverseEquivalence.functor (H)
  letI := LinearAction.along K (E).symm
  ∃ lin : LinearModuleCategory K (U) k,
    letI := lin
    (∀ m : (U), IsFiniteSemisimple m) ∧ IsIndecomposableModuleCategory k K (U) ∧
    ∃ w : MoritaDualEquivalence (C:=K) (D:=D) k (U),
    ∀ {C V : Type (v+1)} [Category.{v} C] [Category.{v} V] [FusionCategory k C]
      [Abelian V] [Linear k V] [FiniteAbelianCategory k V]
      {T : DeligneTensorProduct.{v,v+1} k C (U) V} (X : Extension K T)
      [IsFusionCategory k X.middle], Extension.Prescribed w X

theorem mixed_extensions (r : MoritaDualEquivalence (C:=P) (D:=K) k (R))
    (s : MoritaDualEquivalence (C:=P) (D:=D) k (S))
    (ex : IsExactModuleAction P (R)) (ey : IsExactModuleAction P (S)) :
    MixedExtensions k A B r D := by
  let := RightModules.finiteAbelian_of_preservesFiniteColimits k A.X
  let := RightModules.finiteAbelian_of_preservesFiniteColimits k B.X
  let := RightExactModuleFunctor.finiteBimodules k A B
  let := RestrictAction.action r.reverseEquivalence.functor (H)
  let := LinearAction.along K (E).symm
  obtain ⟨lin,tr,nz,⟨w⟩⟩ := DualModel.precomposition_transport r.reverseEquivalence.functor
    s (E) ex r.exists_nonzero ey
  let : Projective (𝟙_ K) := projective_of_semisimple (IsMultifusionCategory.semisimple (k:=k)) _
  refine ⟨lin,(ModuleWeight.exact k tr).semisimple k,tr.indecomposable k,w,?_⟩
  intro C V _ _ _ _ _ _ T X _
  exact Extension.prescribed_partner w X tr nz

end CatLib.RelativeSequence
