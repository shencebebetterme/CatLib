/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 05:16:22 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.ModuleAction

/-! # The functor from double representations to central monad modules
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

theorem coadjoint_ext₂ {X : C} {E : Type*} [AddCommGroup E] [Module k E]
    {f g : (Z (Z X).1).1.V →ₗ[k] E}
    (h : ∀ (p q : A) (x : X.V), f ((c) (Z X).1 (p ⊗ₜ[k] (c) X (q ⊗ₜ[k] x))) =
      g ((c) (Z X).1 (p ⊗ₜ[k] (c) X (q ⊗ₜ[k] x)))) : f = g := by
  apply coadjoint_ext
  intro p z
  let u := ((c) (Z X).1).toLinearMap.comp (TensorProduct.mk k (A) (Z X).1.V p)
  exact LinearMap.congr_fun (coadjoint_ext k H (X := X) (f := f.comp u) (g := g.comp u)
    (h p)) z

/-- Restrict to the two subalgebras and use their actions as the carrier
and the structure morphism of a central monad module. -/
def centralModule (X : Y₀) : Zₘ where
  «A» := res X
  a := moduleAction k H X
  unit := by
    apply hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (moduleAction k H X).hom.hom ((η₀ (res X)).hom.hom x) = x
    rw [← coadjoint_unit, moduleAction_apply, map_one, map_one, Module.End.one_apply]
  assoc := by
    apply hom_ext
    apply ModuleCat.hom_ext
    apply coadjoint_ext₂ k H (X := res X)
    intro p q x
    let v := (c) (Z (res X)).1 (p ⊗ₜ[k] (c) (res X) (q ⊗ₜ[k] x))
    change (moduleAction k H X).hom.hom
      (((T).adjunction.toMonad.μ.app (res X)).hom.hom v) =
      (moduleAction k H X).hom.hom (((T).map (moduleAction k H X)).hom.hom v)
    unfold v
    erw [coadjoint_mul, coadjoint_map, moduleAction_apply, moduleAction_apply, moduleAction_apply,
      map_mul, map_mul, Module.End.mul_apply]

/-- On all morphisms we keep the original underlying linear maps. -/
def centralModuleFunctor : (Y₀) ⥤ (Zₘ) where
  obj := centralModule k H
  map {X X'} t := {
    f := (V).map t
    h := by
      apply hom_ext
      apply ModuleCat.hom_ext
      apply coadjoint_ext k H (X := res X)
      intro p x
      change (moduleAction k H X').hom.hom (((T).map ((V).map t)).hom.hom
        ((c) (res X) (p ⊗ₜ[k] x))) =
        t.hom.hom ((moduleAction k H X).hom.hom ((c) (res X) (p ⊗ₜ[k] x)))
      erw [coadjoint_map, moduleAction_apply, moduleAction_apply]
      exact (t.comm _ x).symm }

end CatLib.DavydovYetter.Hopf
