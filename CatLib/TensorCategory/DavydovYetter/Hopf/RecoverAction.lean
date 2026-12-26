/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 05:18:52 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.UniqueAction

/-! # Recovery of both subalgebra actions on the same carrier
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Hopf
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct ModuleCat
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

open FiniteModuleRep Coalgebra WithConv QuantumDouble HopfAlgebra
open scoped RingTheory.LinearMap
local notation "A" => ReverseDual k H
local notation "D" => WithConv (Module.Dual k H)
local notation "B" => reconstructed k H
open HopfDouble
open scoped CatLib.FiniteVectorSpaces
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid finiteReverseDual
local notation "C" => FiniteModuleRep k H
local notation "X₀" => RelativeCenter (𝟭 (FiniteModuleRep k H))
local notation "Y₀" => FiniteModuleRep k (reconstructed k H)
local notation "Z₀" => FiniteModuleRep k (ReverseDual k H)
local notation "U" => forgetFinite k H
local notation "P" => finiteRelative k (forgetFinite k H)
local notation "T" => finiteRelative k (𝟭 (FiniteModuleRep k H))
local notation "V" => FiniteModuleRep.restrict k (ofAlgebra k H)
local notation "W" => FiniteModuleRep.restrict k (ofReverse k H)
local notation "Y" => Bar.centralPush (forgetFinite k H)
local notation "F" => CategoryTheory.Equivalence.functor (doubleEquivalence k H)
local notation "N" => CategoryTheory.Equivalence.functor (moduleEquivalence k H)
local notation "M" => RelativeCenter (forgetFinite k H)
local notation "G" => dualModule k H
local notation "L" => freeFinite k (A)
local notation "ι₀" => ofAlgebra k H
local notation "j₀" => ofReverse k H
local notation "Z" => CategoryTheory.Functor.obj (HopfDouble.Relative.free (T))
local notation "η₀" => HopfDouble.Relative.unit (T)
local notation "ρ₀" => fun X => FiniteModuleRep.ρ (CategoryTheory.Functor.obj (F) (Z X))
local notation "c" => coadjointIso k H
local notation "T₀" => HopfDouble.Relative.monad (T)
local notation "Zₘ" => Monad.Algebra (T₀)
local notation "R" => Monad.comparison (HopfDouble.Relative.adjunction (T))
local notation "res" => CategoryTheory.Functor.obj (V)
local notation "E₀" => centralModuleFunctor k H
attribute [local instance] CatLib.Bar.monadAdditive CatLib.Bar.monadLinear

/-- Recover the action of the Hopf algebra. -/
theorem actionOfModule_h (X : Zₘ) (h : H) (x : X.A.V) :
    actionOfModule k H X ((ι₀) h) x = X.A.ρ h x := by
  have e := actionOfModule_apply k H X 1 h x
  rw [doubleSpace_tmul, map_one, one_mul, coadjoint_unit] at e
  exact e.trans (congrArg (fun t : X.A ⟶ X.A => t.hom.hom (X.A.ρ h x)) X.unit)

/-- Recover the original monad action on every pure tensor. -/
theorem actionOfModule_f (X : Zₘ) (f : A) (x : X.A.V) :
    actionOfModule k H X ((j₀) f) x = X.a.hom.hom ((c) X.A (f ⊗ₜ[k] x)) := by
  have e := actionOfModule_apply k H X f 1 x
  rw [doubleSpace_tmul, map_one, mul_one, map_one, Module.End.one_apply] at e
  exact e

/-- The double representation of the given central module. -/
def doubleModule (X : Zₘ) : Y₀ where
  «V» := X.A.V
  ρ := actionOfModule k H X

theorem doubleModule_restrict (X : Zₘ) : res (doubleModule k H X) = X.A := by
  have e : ((V).obj (doubleModule k H X)).ρ = X.A.ρ :=
    AlgHom.ext (fun h => LinearMap.ext (actionOfModule_h k H X h))
  exact congrArg (fun r => FiniteModuleRep.mk X.A.V r) e

/-- Starting with a double representation gives exactly the same action back. -/
theorem double_centralModule (X : Y₀) : doubleModule k H ((E₀).obj X) = X := by
  have e : X.ρ = actionOfModule k H ((E₀).obj X) := by
    apply (actionOfModule_unique k H ((E₀).obj X)).unique
    · intro p h x
      rw [doubleSpace_tmul, map_mul, Module.End.mul_apply]
      exact (centralModule_apply k H X p (X.ρ ((ι₀) h) x)).symm
    · exact actionOfModule_apply k H _
  exact congrArg (fun r => FiniteModuleRep.mk X.V r) e.symm

end CatLib.DavydovYetter.Hopf
