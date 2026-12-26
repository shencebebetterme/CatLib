/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 05:15:28 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.Coadjoint
public import CatLib.TensorCategory.DavydovYetter.CentralMonad

/-! # From double representations to algebras for the central monad

Explicit inverse in GHS Proposition 4.2.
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

theorem coadjoint_ext {X : C} {E : Type*} [AddCommGroup E] [Module k E]
    {f g : (Z X).1.V →ₗ[k] E}
    (h : ∀ (p : A) (x : X.V), f ((c) X (p ⊗ₜ[k] x)) = g ((c) X (p ⊗ₜ[k] x))) :
    f = g := by
  apply LinearMap.ext
  intro z
  obtain ⟨t, rfl⟩ := ((c) X).surjective z
  induction t with
  | tmul p x => exact h p x
  | add t u ht hu => rw [map_add, map_add, map_add, ht, hu]

variable (X : FiniteModuleRep k (reconstructed k H))

/-- The action on pure tensors is the original action of the dual subalgebra. -/
def moduleLinear : (Z (res X)).1.V →ₗ[k] X.V :=
  TensorProduct.lift (X.ρ.comp (j₀)).toLinearMap ∘ₗ ((c) (res X)).symm.toLinearMap

theorem moduleLinear_apply (p : A) (x : X.V) :
    moduleLinear k H X ((c) (res X) (p ⊗ₜ[k] x)) = X.ρ ((j₀) p) x := by
  exact congrArg (TensorProduct.lift (X.ρ.comp (j₀)).toLinearMap)
    (((c) (res X)).symm_apply_apply (p ⊗ₜ[k] x))

/-- H-linearity of the action follows from the mixed relation of the double. -/
def moduleAction : (T₀).obj (res X) ⟶ res X where
  hom := ModuleCat.ofHom (moduleLinear k H X)
  comm h z := by
    change (Z (res X)).1.V at z
    obtain ⟨t, rfl⟩ := ((c) (res X)).surjective z
    induction t with
    | tmul p x =>
      let r := ℛ k h
      let s := fun u => ℛ k (r.right u)
      change moduleLinear k H X ((Z (res X)).1.ρ h _) =
        X.ρ ((ι₀) h) (moduleLinear k H X _)
      rw [coadjoint_action k H (res X) p x h r s, moduleLinear_apply,
        ← Module.End.mul_apply, ← map_mul, doubleCross k H p h r s]
      simp only [map_sum, LinearMap.sum_apply, moduleLinear_apply]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      exact LinearMap.congr_fun (X.ρ.map_mul ((j₀) (translate k H p (r.left u) ((s u).right v)))
        ((ι₀) ((s u).left v))).symm x
    | add t u ht hu =>
      rw [map_add, map_add, map_add, map_add, map_add, ht, hu]

theorem moduleAction_apply (p : A) (x : X.V) :
    (moduleAction k H X).hom.hom ((c) (res X) (p ⊗ₜ[k] x)) = X.ρ ((j₀) p) x :=
  moduleLinear_apply k H X p x

end CatLib.DavydovYetter.Hopf
