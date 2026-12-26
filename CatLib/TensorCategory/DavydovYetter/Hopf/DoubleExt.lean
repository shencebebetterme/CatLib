/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 05:33:51 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.Reduced
public import CatLib.TensorCategory.DavydovYetter.Hopf.Resolution
public import CatLib.CategoryTheory.Homological.Bar.Equivalent

/-! # The relative Ext comparison over the inclusion of H into the double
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
open HopfDouble
open scoped CatLib.FiniteVectorSpaces
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid finiteReverseDual
local notation "T" => finiteRelative k (𝟭 (FiniteModuleRep k H))
attribute [local instance] CatLib.Bar.monadAdditive CatLib.Bar.monadLinear
local notation "s" => CategoryTheory.Equivalence.inverse (doubleEquivalence k H)
local notation "G" => Bar.comonad (T)

variable (X X' : FiniteModuleRep k (reconstructed k H))

/-- Both coefficient modules and all the terms of the resolution on the
left are objects of the category of representations of the double. -/
def doubleExtBarIso :
    (doubleResolution k H X).complex k X' ≅ CatLib.Bar.complex (G).ε ((s).obj X) k ((s).obj X') :=
  (CatLib.Bar.equivalentIso (T).adjunction (inductionAdjunction k H)
    (doubleEquivalence k H) (doubleForget k H).symm k ((s).obj X) ((s).obj X')
    ((doubleEquivalence k H).counitIso.app X)
    ((doubleEquivalence k H).counitIso.app X')).symm

/-- Faitg–Gainutdinov–Schweigert (62), with the relative Ext groups
computed using the induction–restriction resolution. -/
def doubleExtEquiv (n : ℕ) :
    (Bar.complex k (T) ((s).obj X) ((s).obj X')).homology n ≃ₗ[k]
      CatLib.Bar.relativeExt (inductionAdjunction k H) X k X' n :=
  (Bar.cohomologyEquiv k (T) ((s).obj X) ((s).obj X') n).symm.trans
    ((HomologicalComplex.homologyFunctor _ _ n).mapIso
      (doubleExtBarIso k H X X')).symm.toLinearEquiv

end CatLib.DavydovYetter.Hopf
