/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 04:42:10 +08:00
-/
module
public import CatLib.HopfAlgebra.FiniteModuleRep.FiniteRigid

public import CatLib.TensorCategory.DavydovYetter.Hopf.Action
public import CatLib.TensorCategory.DavydovYetter.ModelExt
public import CatLib.TensorCategory.DavydovYetter.RelativeExt
public import CatLib.HopfAlgebra.FiniteModuleRep.TensorCategory

/-! # Cohomology of the fiber functor with arbitrary coefficients

FGS Lemma 5.1(2) over any field. Ext is computed in the category of
finite-dimensional representations of the opposite convolution dual,
with the same comparison in every degree.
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

open FiniteModuleRep Coalgebra
local notation "U" => forgetFinite k H
local notation "L" => regular k H
open FiniteRightComodule
local notation "M" => FiniteRightComodule k (Coopposite H)
local notation "Z" => RelativeCenter (forgetFinite k H)
open WithConv QuantumDouble
open scoped RingTheory.LinearMap
local notation "A" => ReverseDual k H
local notation "F" => CategoryTheory.Equivalence.functor (moduleEquivalence k H)
local notation "D" => WithConv (Module.Dual k H)
attribute [local instance] finiteReverseDual
open Abelian HopfDouble
open scoped CatLib.FiniteVectorSpaces
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid
local notation "B" => FiniteModuleRep k (ReverseDual k H)
local notation "P" => finiteRelative k (forgetFinite k H)
local notation "DY" => fun X Y n => HomologicalComplex.homology
  (Bar.complex k (P) (CategoryTheory.Functor.obj (F) X) (CategoryTheory.Functor.obj (F) Y)) n

local instance enoughDual : EnoughProjectives (B) :=
  (FiniteModuleRep.finiteAbelian k (A)).toEnoughProjectives

local instance hasExtDual : HasExt.{u} (B) := by
  exact hasExt_of_enoughProjectives _


/-- The cohomology of the forgetful functor with arbitrary central
coefficients, identified with ordinary Ext of dual modules. -/
def extEquiv : ∀ (X Y : B) (n : ℕ), DY X Y n ≃ₗ[k] Ext.{u} X Y n :=
  Bar.modelExtEquiv k (P) (FiniteVectorSpaces.semisimple k) (moduleEquivalence k H)

/-- The comparison also identifies composition of extensions. -/
theorem extEquiv_yoneda :
    Bar.PreservesYoneda k (P) (moduleEquivalence k H) (extEquiv k H) :=
  Bar.modelExtEquiv_preserves k (P) (FiniteVectorSpaces.semisimple k) (moduleEquivalence k H)

end CatLib.DavydovYetter.Hopf
