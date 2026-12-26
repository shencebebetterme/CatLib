/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 05:17:17 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.CentralModule

/-! # The equivalence in GHS Proposition 4.2

It is compatible with both forgetful functors to the original module
category and with the comparison functor for the central monad.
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

instance : (E₀).Additive where
  map_add := by intros; rfl

instance : (E₀).Linear k where
  map_smul := by intros; rfl

/-- Forgetting the central monad action means restricting to H. -/
theorem centralModule_forget :
    (E₀) ⋙ (T₀).forget = (V) := rfl

/-- The two routes from central objects to monad algebras coincide. -/
def doubleModuleIso : (F) ⋙ (E₀) ≅ (R) :=
  NatIso.ofComponents (fun X => Monad.Algebra.isoMk ((doubleForget k H).app X) (by
    apply hom_ext
    apply ModuleCat.hom_ext
    apply coadjoint_ext k H (X := res ((F).obj X))
    intro p x
    let e := ((doubleForget k H).app X).hom
    change ((T).counit X).hom.hom (((T).map e).hom.hom
      ((c) (res ((F).obj X)) (p ⊗ₜ[k] x))) =
      (moduleAction k H ((F).obj X)).hom.hom ((c) (res ((F).obj X)) (p ⊗ₜ[k] x))
    erw [coadjoint_map k H e, coadjoint_counit, moduleAction_apply]
    rfl)) (by intros; rfl)

instance : (E₀).IsEquivalence := by
  have : ((F) ⋙ (E₀)).IsEquivalence :=
    CategoryTheory.Functor.isEquivalence_of_iso (doubleModuleIso k H).symm
  exact CategoryTheory.Functor.isEquivalence_of_comp_left (F) (E₀)

/-- Double modules are precisely central monad modules. -/
def centralModuleEquivalence : (Y₀) ≌ (Zₘ) := (E₀).asEquivalence

/-- The structure morphism of the central module recovers the dual action. -/
theorem centralModule_apply (X : Y₀) (p : A) (x : X.V) :
    ((E₀).obj X).a.hom.hom ((c) (res X) (p ⊗ₜ[k] x)) = X.ρ ((j₀) p) x :=
  moduleAction_apply k H X p x

end CatLib.DavydovYetter.Hopf
