/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 05:11:38 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.DualRestriction
public import CatLib.HopfAlgebra.FiniteModuleRep.FreeFinite
public import CatLib.CategoryTheory.Homological.Bar.Equivalent

/-! # The underlying dual module of the free central object

Compute the free object first over vector spaces. Base change then
identifies the underlying dual representation of any free central object
with a free module, keeping track of its generators.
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
local notation "a" => freeFiniteAdjunction k (A)
local notation "b" => Sigma.snd (cofreeAdjunction k H)
local notation "i" => ofAlgebra k H
local notation "j" => ofReverse k H

local notation "m" => CatLib.Bar.freeComparison (HopfDouble.Relative.adjunction (P)) (a)
  (CategoryTheory.Functor.asEquivalence (G)) (dualModuleForget k H)

/-- Free objects over vector spaces are free modules over the dual. -/
def freeFiberIso (X : FGModuleCat.{u} k) :
    (L).obj X ≅ (G).obj ((P).free.obj X) :=
  asIso ((m) X)

theorem freeFiberIso_unit (X : FGModuleCat.{u} k) (x : X) :
    (freeFiberIso k H X).hom.hom.hom ((1 : A) ⊗ₜ[k] x) =
      ((P).unit X).hom.hom x := by
  have h := CatLib.Bar.homEquiv_freeComparison (P).adjunction (a) (G).asEquivalence
    (dualModuleForget k H) X
  exact congrArg (fun g : X ⟶ (forgetFinite k (A)).obj ((G).obj ((P).free.obj X)) =>
    g.hom.hom x) h

/-- The free central object, restricted to the dual algebra. -/
def freeDualIso (X : C) :
    (L).obj ((U).obj X) ≅ (W).obj ((F).obj ((T).free.obj X)) :=
  haveI := Bar.freeBaseChange_iso (b) (P) (T) X
  freeFiberIso k H ((U).obj X) ≪≫
    (G).mapIso (asIso (Bar.freeBaseChange (P) (T) X)) ≪≫
      (doubleDualIso k H).symm.app ((T).free.obj X)

theorem freeDualIso_unit (X : C) (x : X.V) :
    (freeDualIso k H X).hom.hom.hom ((1 : A) ⊗ₜ[k] x) = ((T).unit X).hom.hom x := by
  change (Bar.freeBaseChange (P) (T) X).f.hom.hom
    ((freeFiberIso k H ((U).obj X)).hom.hom.hom ((1 : A) ⊗ₜ[k] x)) = _
  erw [freeFiberIso_unit]
  exact congrArg (fun g : (U).obj X ⟶ (U).obj ((T).free.obj X).1 => g.hom.hom x)
    (Bar.unit_freeBaseChange (P) (T) X)

end CatLib.DavydovYetter.Hopf
