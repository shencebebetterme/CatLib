/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 05:03:02 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.CoregularIso
public import CatLib.HopfAlgebra.FiniteModuleRep.FreeHochschild
public import CatLib.CategoryTheory.Homological.Bar.Equivalent
public import CatLib.TensorCategory.DavydovYetter.CentralMonad

/-! # The Hochschild complex of the dual and the coregular coefficient

GHS Theorem 4.11. The algebra uses precisely the reversed coproduct
of (4.3), and the comparison is defined over any field.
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

/-- The augmentation of the algebra in GHS (4.3). -/
theorem reverse_counit (f : A) : (χ) f = f.ofConv (Coopposite.of (1 : H)) := rfl

/-- The tensor equivalence in FGS Lemma 5.1 lies over vector spaces. -/
def moduleForgetIso :
    forgetFinite k (A) ≅ (F) ⋙ RelativeCenter.forget (U) :=
  NatIso.ofComponents
    (fun X => InducedCategory.isoMk (moduleSpace k H X).symm.toModuleIso)
    (by intros; rfl)

/-- Compare the free-module and relative-center comonads over vector spaces. -/
def moduleBarIso :
    CatLib.Bar.complex (freeFiniteAdjunction k (A)).counit I k I ≅
      CatLib.Bar.complex (Bar.comonad (P)).ε J k J :=
  CatLib.Bar.equivalentIso (freeFiniteAdjunction k (A)) (P).adjunction
    (moduleEquivalence k H) (moduleForgetIso k H) k (I) (I)
    (Functor.Monoidal.εIso (F)).symm (Functor.Monoidal.εIso (F)).symm

/-- GHS (4.24) with the central bar complex of the forgetful functor. -/
def hochschildFiberIso :
    HH ≅ CatLib.Bar.complex (Bar.comonad (P)).ε J k J :=
  (barHochschildIso k (A) (χ)).symm ≪≫ moduleBarIso k H

/-- GHS Theorem 4.11 in the relative center of the identity. -/
def hochschildCoregularIso :
    HH ≅ CatLib.Bar.complex (Bar.comonad (T)).ε K k (coregularCoefficient k H) :=
  hochschildFiberIso k H ≪≫ coregularBarIso k H

/-- GHS Theorem 4.11 in the category of central monad modules. -/
def hochschildModuleIso :
    HH ≅ Bar.moduleComplex k (T) K (coregularCoefficient k H) :=
  hochschildCoregularIso k H ≪≫
    CatLib.Bar.monadicIso (T).adjunction k (K) (coregularCoefficient k H)

end CatLib.DavydovYetter.Hopf
