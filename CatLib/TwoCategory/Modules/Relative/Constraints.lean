/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:43:35 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.Associator
public import CatLib.TwoCategory.Modules.Relative.Comparison
public import CatLib.TwoCategory.Modules.Relative.Outer
public import CatLib.TwoCategory.Modules.Relative.LeftUnit

/-! # Associator and unit equivalences of finite semisimple bimodules

Choose the trilinear comparison of the two bracketings and the two
comparisons with the regular bimodule. Each is an equivalence in the
bicategory, with a natural computation isomorphism on pure tensors.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
universe u

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C D E K : Type (u+1)} [Category.{u} C] [Category.{u} D] [Category.{u} E] [Category.{u} K]
    [FusionCategory k C] [FusionCategory k D] [FusionCategory k E] [FusionCategory k K]
    (M : FiniteSemisimpleBimoduleCategory.{u+1,u} k C D)
    (N : FiniteSemisimpleBimoduleCategory.{u+1,u} k D E)
    (P : FiniteSemisimpleBimoduleCategory.{u+1,u} k E K)

section Associator
local notation "U" => M.relativeTensor N
local notation "V" => relativeTensor (M.relativeProduct N) P
local notation "W" => N.relativeTensor P
local notation "S" => M.relativeTensor (N.relativeProduct P)

/-- The bimodule equivalence from the left bracketing to the right bracketing. -/
def relativeAssociator :
    Bicategory.Equivalence ((M.relativeProduct N).relativeProduct P)
      (M.relativeProduct (N.relativeProduct P)) :=
  ofBimoduleEquivalence ((U).exists_associator (V) (W) (S)).choose

/-- Natural comparison implementing reassociation on the trilinear pairing. -/
def relativeAssociatorIso :
    (U).tensor.obj.tripleLeft (V).tensor.obj ⋙ (M.relativeAssociator N P).hom.obj.toFunctor ≅
      (W).tensor.obj.tripleRight (S).tensor.obj :=
  ((U).exists_associator (V) (W) (S)).choose_spec.choose

/-- The comparison is compatible with both middle balances and both outer actions. -/
theorem relativeAssociator_isReassociation :
    BalancedBifunctor.IsReassociation (U).outer
      ((V).outer.postcompose (M.relativeAssociator N P).hom.obj) (W).outer (S).outer
      (M.relativeAssociatorIso N P) :=
  ((U).exists_associator (V) (W) (S)).choose_spec.choose_spec.2

/-- On exterior tensors the associator sends `((m,n),p)` to `(m,(n,p))`. -/
def relativeAssociator_pure (m : M.carrier) (n : N.carrier) (p : P.carrier) :
    (M.relativeAssociator N P).hom.obj.toFunctor.obj
        ((V).tensor.obj.toFunctor.obj ((U).tensor.obj.toFunctor.obj (m,n),p)) ≅
      (S).tensor.obj.toFunctor.obj (m,(W).tensor.obj.toFunctor.obj (n,p)) :=
  (M.relativeAssociatorIso N P).app (m,n,p)

end Associator

section LeftUnitor
local notation "X" => relativeProduct (regular k C) M
local notation "T" => relativeTensor (regular k C) M
/-- The regular left pairing with the same target universes as the relative product. -/
abbrev regularLeftTensor : BimoduleTensorProduct.{u,u+1} k C C D C M.carrier M.carrier :=
  M.regularLeftProduct

local notation "A" => M.regularLeftTensor

/-- The left action identifies the product with its regular left factor removed. -/
def relativeLeftUnitor : Bicategory.Equivalence (X) M :=
  ofBimoduleEquivalence
    ((T).comparisonEquivalence (A) (X).leftBy (X).rightBy M.leftBy M.rightBy)

/-- The left unitor agrees with the action as a balanced bifunctor. -/
def relativeLeftUnitorIso :
    (T).tensor.obj.postcompose M.relativeLeftUnitor.hom.obj.toFunctor ≅ (A).tensor.obj :=
  (T).toRelativeDeligneTensorProduct.comparisonTensorIso (A).toRelativeDeligneTensorProduct

/-- This comparison intertwines the two outer actions. -/
theorem relativeLeftUnitor_linear :
    BalancedBifunctor.IsLinearIso ((T).outer.postcompose M.relativeLeftUnitor.hom.obj)
      (A).outer M.relativeLeftUnitorIso :=
  (T).comparisonEquivalence_linear (A) (X).leftBy (X).rightBy M.leftBy M.rightBy

/-- The left unitor evaluates a pure tensor by the left action. -/
def relativeLeftUnitor_pure (c : C) (m : M.carrier) :
    M.relativeLeftUnitor.hom.obj.toFunctor.obj ((T).tensor.obj.toFunctor.obj (c,m)) ≅ c ⊙ₗ m :=
  (BalancedBifunctor.forget.mapIso M.relativeLeftUnitorIso).app (c,m)

end LeftUnitor

section RightUnitor
local notation "X" => M.relativeProduct (regular k D)
local notation "T" => M.relativeTensor (regular k D)
/-- The regular right pairing with the same target universes as the relative product. -/
abbrev regularRightTensor : BimoduleTensorProduct.{u,u+1} k C D D M.carrier D M.carrier :=
  M.regularRightProduct

local notation "A" => M.regularRightTensor

/-- The right action identifies the product with its regular right factor removed. -/
def relativeRightUnitor : Bicategory.Equivalence (X) M :=
  ofBimoduleEquivalence
    ((T).comparisonEquivalence (A) (X).leftBy (X).rightBy M.leftBy M.rightBy)

/-- The right unitor agrees with the action as a balanced bifunctor. -/
def relativeRightUnitorIso :
    (T).tensor.obj.postcompose M.relativeRightUnitor.hom.obj.toFunctor ≅ (A).tensor.obj :=
  (T).toRelativeDeligneTensorProduct.comparisonTensorIso (A).toRelativeDeligneTensorProduct

/-- This comparison intertwines the two outer actions. -/
theorem relativeRightUnitor_linear :
    BalancedBifunctor.IsLinearIso ((T).outer.postcompose M.relativeRightUnitor.hom.obj)
      (A).outer M.relativeRightUnitorIso :=
  (T).comparisonEquivalence_linear (A) (X).leftBy (X).rightBy M.leftBy M.rightBy

/-- The right unitor evaluates a pure tensor by the right action. -/
def relativeRightUnitor_pure (m : M.carrier) (d : D) :
    M.relativeRightUnitor.hom.obj.toFunctor.obj ((T).tensor.obj.toFunctor.obj (m,d)) ≅ m ⊙ᵣ d :=
  (BalancedBifunctor.forget.mapIso M.relativeRightUnitorIso).app (m,d)

end RightUnitor

end CatLib.FiniteSemisimpleBimoduleCategory
