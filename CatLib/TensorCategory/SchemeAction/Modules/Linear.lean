/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 08:20:29 +08:00
-/
module

public import CatLib.TensorCategory.SchemeAction.Modules.Coefficients
public import CatLib.HopfAlgebra.FiniteModuleRep.TransposeMonoidal
public import CatLib.HopfAlgebra.FiniteModuleRep.TensorCategory
public import CatLib.HopfAlgebra.FiniteModuleRep.FiniteRigid
public import CatLib.TensorCategory.Module.ActionFirstExact
public import Mathlib.CategoryTheory.Monoidal.Action.End

/-! # Linear action on ordinary finite modules and exactness in both arguments -/
@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
namespace SchemeAction
open Bimonad.Induced Functor.OplaxMonoidal
variable {k : Type u} [Field k] {D : Type*} [Category.{u} D] [TensorCategory k D]
  {T : Monad D} [IsBimonad T]
local notation "K" => T.obj (𝟙_ D)
local notation "U" => 𝟙_ D
local notation "F" => T.toFunctor
open scoped TensorProduct
variable {H : Type u} [Ring H] [HopfAlgebra k H]
variable {V W : FiniteModuleRep k H} (s : Family k H T)
namespace Family
open FiniteModuleRep Preadditive
variable {X Y : D}

open MonoidalLeftAction
attribute [local instance] endofunctorMonoidalCategory
variable [FiniteAbelianCategory k D]

@[instance_reducible] def onModules : MonoidalLeftAction (FiniteModuleRep k H) D := by
  let := s.comm
  let := s.action
  exact actionOfMonoidalFunctorToEndofunctorMop
    ((transposition k H).inverse ⋙ curriedActionMop _ D)

theorem left_exact (V : FiniteModuleRep k H) :
    letI := s.onModules
    PreservesFiniteLimits (actionLeft D V) ∧ PreservesFiniteColimits (actionLeft D V) := by
  let := s.finite
  let := CatLib.FiniteModuleRep.finiteRigid (k := k) (H := H)
  let := s.onModules
  exact actionLeft_exact V

theorem right_lex (X : D) :
    letI := s.onModules
    PreservesFiniteLimits (actionRight (FiniteModuleRep k H) X) := by
  let := s.comm
  let := (s.parameterAdj X).isRightAdjoint
  exact inferInstanceAs (PreservesFiniteLimits ((transposition k H).inverse ⋙ s.parameter X))

theorem linearModule :
    letI := s.onModules
    LinearModuleCategory (FiniteModuleRep k H) D k := by
  let := s.comm
  let := s.finite
  let := CatLib.FiniteModuleRep.finiteRigid (k := k) (H := H)
  let := ringCategory k H
  let := s.onModules
  have (X : D) : PreservesFiniteLimits (actionRight (FiniteModuleRep k H) X) := s.right_lex X
  refine {
    additive_left V := by
      let := (s.left_exact V).1
      exact Functor.additive_of_preserves_binary_products _
    linear_left := ?_
    linear_right := ?_
    leftExact_right := this
    rightExact_right := actionRight_preservesFiniteColimits k }
  · intro V
    constructor
    intro X Y f r
    let := s.additive
    let := s.linear
    change s.map (𝟙 (covectors V)) (r • f) = r • s.map (𝟙 (covectors V)) f
    apply s.act_ext
    intro p
    rw [Linear.smul_comp,s.map_eval,s.map_eval,Functor.map_smul,Linear.comp_smul]
  · intro X
    constructor
    intro V W f r
    change s.map (transpose (r • f)) (𝟙 X) = r • s.map (transpose f) (𝟙 X)
    apply s.act_ext
    intro p
    rw [Linear.smul_comp,s.map_eval,s.map_eval]
    have h : (transpose (r • f)).hom.hom p = r • (transpose f).hom.hom p := by
      change Module.Dual k W.V at p
      exact LinearMap.ext fun x => map_smul p r (f.hom.hom x)
    rw [h,map_smul,Linear.smul_comp]

end Family
end SchemeAction
end CatLib
