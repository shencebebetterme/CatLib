/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 05:17:48 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.ModuleEquivalence

/-! # The unique double action on the given vector space

GHS Proposition 4.2, including uniqueness on the nose and the formula on
all pure tensors.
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

/-- Intertwiners of monad modules respect the dual action. -/
theorem module_comm {X X' : Zₘ} (t : X ⟶ X') (p : A) (x : X.A.V) :
    t.f.hom.hom (X.a.hom.hom ((c) X.A (p ⊗ₜ[k] x))) =
      X'.a.hom.hom ((c) X'.A (p ⊗ₜ[k] t.f.hom.hom x)) := by
  refine (congrArg (fun g : (Z X.A).1 ⟶ X'.A => g.hom.hom ((c) X.A (p ⊗ₜ[k] x)))
    t.h.symm).trans ?_
  exact congrArg X'.a.hom.hom (coadjoint_map k H t.f p x)

/-- The double action on the actual carrier of a central monad module. -/
def actionOfModule (X : Zₘ) : (B) →ₐ[k] Module.End k X.A.V :=
  let e := (E₀).objObjPreimageIso X
  let l := ((FiniteModuleRep.forget k H).mapIso ((T₀).forget.mapIso e)).toLinearEquiv
  (l.conjAlgEquiv k).toAlgHom.comp ((E₀).objPreimage X).ρ

theorem actionOfModule_apply (X : Zₘ) (p : A) (h : H) (x : X.A.V) :
    actionOfModule k H X (doubleSpace k H (p ⊗ₜ[k] h)) x =
      X.a.hom.hom ((c) X.A (p ⊗ₜ[k] X.A.ρ h x)) := by
  let O := (E₀).objPreimage X
  let e := (E₀).objObjPreimageIso X
  let l := ((FiniteModuleRep.forget k H).mapIso ((T₀).forget.mapIso e)).toLinearEquiv
  obtain ⟨z, rfl⟩ := l.surjective x
  change l (O.ρ (doubleSpace k H (p ⊗ₜ[k] h)) (l.symm (l z))) = _
  rw [LinearEquiv.symm_apply_apply, doubleSpace_tmul, map_mul, Module.End.mul_apply,
    ← moduleAction_apply k H O]
  refine (module_comm k H e.hom p (((E₀).obj O).A.ρ h z)).trans ?_
  rw [e.hom.f.comm]
  rfl

/-- The action is determined by (4.9). -/
theorem actionOfModule_unique (X : Zₘ) :
    ∃! d : (B) →ₐ[k] Module.End k X.A.V,
      ∀ (p : A) (h : H) (x : X.A.V), d (doubleSpace k H (p ⊗ₜ[k] h)) x =
        X.a.hom.hom ((c) X.A (p ⊗ₜ[k] X.A.ρ h x)) := by
  refine ⟨actionOfModule k H X, actionOfModule_apply k H X, ?_⟩
  intro d hd
  apply AlgHom.ext
  intro y
  obtain ⟨t, rfl⟩ := (doubleSpace k H).surjective y
  induction t with
  | tmul p h =>
    apply LinearMap.ext
    intro x
    rw [hd, actionOfModule_apply]
  | add t u ht hu => rw [map_add, map_add, map_add, ht, hu]

end CatLib.DavydovYetter.Hopf
