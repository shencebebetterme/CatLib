/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 05:04:06 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.Hochschild

/-! # The Hochschild complex and both Davydov–Yetter complexes

The lift only accounts for the universe of objects quantified over
by a natural family.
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
open Module QuantumDouble WithConv HopfAlgebra
open scoped RingTheory.LinearMap
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid
local notation "J" => 𝟙_ (RelativeCenter (forgetFinite k H))
local notation "D" => Module.Dual k H
local notation "Q" => coregular k H

open HopfDouble
open scoped CatLib.FiniteVectorSpaces
local notation "R" => RelativeCenter (𝟭 (FiniteModuleRep k H))
local notation "C" => FiniteModuleRep k H
local notation "P" => finiteRelative k (forgetFinite k H)
local notation "T" => finiteRelative k (𝟭 (FiniteModuleRep k H))
local notation "E" => Sigma.snd (cofreeAdjunction k H)
local notation "K" => 𝟙_ (RelativeCenter (𝟭 (FiniteModuleRep k H)))
attribute [local instance] finiteReverseDual hopfCop dualHopfAlgebra
local notation "A" => ReverseDual k H
local notation "F" => CategoryTheory.Equivalence.functor (moduleEquivalence k H)
local notation "B" => FiniteModuleRep k (ReverseDual k H)
local notation "I" => 𝟙_ (FiniteModuleRep k (ReverseDual k H))
local notation "χ" => Bialgebra.counitAlgHom k (ReverseDual k H)
local notation "HH" => AugmentedHochschild.complex k (A) (χ)

/-- The upper horizontal comparison of GHS §4.3. -/
def hochschildDYIso :
    ((ModuleCat.uliftFunctor.{u+1,u} k).mapHomologicalComplex _).obj (HH) ≅
      Bar.complex k (P) J J :=
  ((ModuleCat.uliftFunctor.{u+1,u} k).mapHomologicalComplex _).mapIso
      (hochschildFiberIso k H) ≪≫ Bar.comparisonIso k (P) (J) (J)

/-- Hochschild and Davydov–Yetter cochains of the identity with a nontrivial coefficient. -/
def coregularDYIso :
    ((ModuleCat.uliftFunctor.{u+1,u} k).mapHomologicalComplex _).obj (HH) ≅
      Bar.complex k (T) K (coregularCoefficient k H) :=
  ((ModuleCat.uliftFunctor.{u+1,u} k).mapHomologicalComplex _).mapIso
      (hochschildCoregularIso k H) ≪≫
    Bar.comparisonIso k (T) (K) (coregularCoefficient k H)

/-- The unlifted linear identifications on cohomology. -/
def hochschildDYEquiv (n : ℕ) :
    (HH).homology n ≃ₗ[k] (Bar.complex k (P) J J).homology n :=
  ((HomologicalComplex.homologyFunctor _ _ n).mapIso (hochschildFiberIso k H)).toLinearEquiv.trans
    (Bar.cohomologyEquiv k (P) (J) (J) n)

def hochschildCoregularEquiv (n : ℕ) :
    (HH).homology n ≃ₗ[k] (Bar.complex k (T) K (coregularCoefficient k H)).homology n :=
  (hochschildDYEquiv k H n).trans (coregularEquiv k H n)

end CatLib.DavydovYetter.Hopf
