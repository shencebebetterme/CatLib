/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 05:19:17 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.RecoverAction
public import Mathlib.CategoryTheory.IsoCat

/-! # Strict isomorphism of the two categories in GHS Proposition 4.2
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

private theorem algebra_eq {E : Type*} [Category* E] {T' : Monad E}
    {X X' : T'.Algebra} (e : X.A = X'.A)
    (h : T'.map (eqToHom e) ≫ X'.a = X.a ≫ eqToHom e) : X = X' := by
  cases X
  cases X'
  cases e
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id, id_comp, comp_id] at h
  congr 1
  exact h.symm

/-- The canonical identification of the carriers is the identity on vectors. -/
theorem restrict_eqToHom (X : Zₘ) (x : X.A.V) :
    (eqToHom (doubleModule_restrict k H X)).hom.hom x = x := by
  let e := doubleModule_restrict k H X
  have d : (eqToHom e).hom = 𝟙 X.A.V :=
    eqToHom_map (FiniteModuleRep.forget k H) e
  rw [d]
  rfl

/-- The inverse operation recovers a central module on the nose. -/
theorem central_doubleModule (X : Zₘ) : (E₀).obj (doubleModule k H X) = X := by
  let O := doubleModule k H X
  let t : res O ⟶ X.A := eqToHom (doubleModule_restrict k H X)
  apply algebra_eq (doubleModule_restrict k H X)
  apply hom_ext
  apply ModuleCat.hom_ext
  apply coadjoint_ext k H (X := res O)
  intro p x
  change X.a.hom.hom (((T).map t).hom.hom ((c) (res O) (p ⊗ₜ[k] x))) =
    t.hom.hom ((moduleAction k H O).hom.hom ((c) (res O) (p ⊗ₜ[k] x)))
  erw [coadjoint_map, moduleAction_apply]
  have d (y : (res O).V) : t.hom.hom y = y := restrict_eqToHom k H X y
  rw [d, d]
  exact (actionOfModule_f k H X p x).symm

instance centralModule_isIso : (E₀).IsIso where
  bijective_obj := Function.bijective_iff_has_inverse.mpr
    ⟨doubleModule k H, double_centralModule k H, central_doubleModule k H⟩

/-- GHS Proposition 4.2. Both inverse laws are equalities of functors. -/
def centralModuleIso : IsoCat (Y₀) (Zₘ) := (E₀).asIsomorphism

end CatLib.DavydovYetter.Hopf
