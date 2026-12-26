/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 05:24:13 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.Differential
public import CatLib.CategoryTheory.Homological.Bar.FaceSign
public import CatLib.CategoryTheory.Homological.Bar.ModuleCongr

/-! # Comparison with the reduced cochains in GHS Corollary 4.3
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
local notation "B" => reconstructed k H
open HopfDouble
open scoped CatLib.FiniteVectorSpaces
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid finiteReverseDual
local notation "C" => FiniteModuleRep k H
local notation "X₀" => RelativeCenter (𝟭 (FiniteModuleRep k H))
local notation "Y₀" => FiniteModuleRep k (reconstructed k H)
local notation "T" => finiteRelative k (𝟭 (FiniteModuleRep k H))
local notation "T₀" => HopfDouble.Relative.monad (T)
local notation "R" => Monad.comparison (HopfDouble.Relative.adjunction (T))
local notation "E₀" => centralModuleFunctor k H
attribute [local instance] CatLib.Bar.monadAdditive CatLib.Bar.monadLinear
local notation "s" => CategoryTheory.Equivalence.inverse (doubleEquivalence k H)
local notation "F" => CategoryTheory.Equivalence.functor (doubleEquivalence k H)
local notation "G" => Bar.comonad (T)

variable (X X' : FiniteModuleRep k (reconstructed k H))

/-- The central object of a given double module, after monadic comparison. -/
def centralComparison : (R).obj ((s).obj X) ≅ (E₀).obj X :=
  ((doubleModuleIso k H).app ((s).obj X)).symm ≪≫
    (E₀).mapIso ((doubleEquivalence k H).counitIso.app X)

/-- The central comonad cochains are identified with the H-intertwiners,
using exactly the sign convention in GHS Remark 4.4. -/
def doubleBarIso :
    CatLib.Bar.complex (G).ε ((s).obj X) k ((s).obj X') ≅ doubleComplex k H X X' :=
  CatLib.Bar.faceIso (T).adjunction k ((s).obj X) ((s).obj X') ≪≫
    MonadBar.complexCongr (centralComparison k H X) (centralComparison k H X') k

/-- GHS Corollary 4.3. The source differential is evaluated in
`differential_word` and the target differential in `Bar.d_apply`. -/
def doubleDYIso :
    ((ModuleCat.uliftFunctor.{u+1,u} k).mapHomologicalComplex _).obj (doubleComplex k H X X') ≅
      Bar.complex k (T) ((s).obj X) ((s).obj X') :=
  ((ModuleCat.uliftFunctor.{u+1,u} k).mapHomologicalComplex _).mapIso
      (doubleBarIso k H X X').symm ≪≫
    Bar.comparisonIso k (T) ((s).obj X) ((s).obj X')

def doubleDYEquiv (n : ℕ) :
    (doubleComplex k H X X').homology n ≃ₗ[k]
      (Bar.complex k (T) ((s).obj X) ((s).obj X')).homology n :=
  ((HomologicalComplex.homologyFunctor _ _ n).mapIso (doubleBarIso k H X X')).symm.toLinearEquiv.trans
    (Bar.cohomologyEquiv k (T) ((s).obj X) ((s).obj X') n)

end CatLib.DavydovYetter.Hopf
