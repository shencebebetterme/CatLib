/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 07:22:51 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.XiExt
public import CatLib.TensorCategory.DavydovYetter.Hopf.DoubleExt

/-! # Davydov–Yetter cohomology of a factorizable Hopf algebra via coproduct restriction
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Hopf
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

open FiniteModuleRep Coalgebra WithConv QuantumDouble HopfAlgebra
open scoped RingTheory.LinearMap
local notation "B" => reconstructed k H
open QuasitriangularStructure
open scoped ModuleCat
local notation "T" => H ⊗[k] H
variable (q : QuasitriangularStructure k H)
local notation "Ξ" => xi k H q
variable (hq : q.IsFactorizable)
local notation "D₀" => FiniteModuleRep k (B)
local notation "T₀" => FiniteModuleRep k (T)
local notation "H₀" => FiniteModuleRep k H
local notation "V" => FiniteModuleRep.restrict k (ofAlgebra k H)
local notation "U" => FiniteModuleRep.restrict k (Bialgebra.comulAlgHom k H)
local notation "a" => Diagonal.adjunction k H
local notation "b" => inductionAdjunction k H
local notation "F" => FiniteModuleRep.restrict k (Ξ)
local notation "I" => FiniteModuleRep.unit k (T)
local notation "J" => FiniteModuleRep.unit k (B)
open HopfDouble
open scoped CatLib.FiniteVectorSpaces
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid finiteReverseDual
local notation "P" => finiteRelative k (𝟭 (FiniteModuleRep k H))
local notation "Z" => RelativeCenter (𝟭 (FiniteModuleRep k H))
local notation "E" => doubleEquivalence k H
local notation "O" => 𝟙_ (Z)

/-- The central unit corresponds to the trivial representation of the double. -/
def doubleUnit : (E).functor.obj (O) ≅ (J) :=
  (Functor.Monoidal.εIso (QuantumDouble.comparison k H)).symm

/-- Equations (62) and Proposition 5.6 for trivial coefficients. -/
def xiUnitComplex :
    CatLib.Bar.complex (Bar.comonad (P)).ε (O) k (O) ≅
      CatLib.Bar.complex (a).counit (I) k (I) :=
  let e := doubleUnit k H ≪≫ (xiUnit k H q).symm
  CatLib.Bar.equivalentIso (P).adjunction (b) (E) (doubleForget k H).symm k (O) (O) e e ≪≫
    xiComplexIso k H q hq (I) (I)

def xiUnitExt (n : ℕ) :
    (Bar.complex k (P) (O) (O)).homology n ≃ₗ[k]
      CatLib.Bar.relativeExt (a) (I) k (I) n :=
  (Bar.cohomologyEquiv k (P) (O) (O) n).symm.trans
    ((HomologicalComplex.homologyFunctor _ _ n).mapIso
      (xiUnitComplex k H q hq)).toLinearEquiv

end CatLib.DavydovYetter.Hopf
