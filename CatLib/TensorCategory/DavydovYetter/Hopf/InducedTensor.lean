/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 05:14:45 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.Induction

/-! # The balanced tensor product description of induction

The universal property is for all balanced bilinear maps, without
requiring equivariance or finite dimensionality of the codomain.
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
local notation "a" => freeFiniteAdjunction k (A)
local notation "b" => Sigma.snd (cofreeAdjunction k H)
local notation "ι₀" => ofAlgebra k H
local notation "j₀" => ofReverse k H
local notation "Z" => CategoryTheory.Functor.obj (HopfDouble.Relative.free (T))
local notation "η₀" => HopfDouble.Relative.unit (T)
local notation "ρ₀" => fun X => FiniteModuleRep.ρ (CategoryTheory.Functor.obj (F) (Z X))
local notation "c" => coadjointIso k H

variable (X : FiniteModuleRep k H)

/-- The universal balanced map `D(H) × V → Ind(V)`. -/
def induceTensor : (B) →ₗ[k] X.V →ₗ[k] (Z X).1.V :=
  LinearMap.lcomp k _ (η₀ X).hom.hom ∘ₗ (ρ₀ X).toLinearMap

theorem induceTensor_apply (d : B) (x : X.V) :
    induceTensor k H X d x = ρ₀ X d ((η₀ X).hom.hom x) := rfl

/-- GHS (4.19), multiplication on the first factor. -/
theorem induceTensor_action (d e : B) (x : X.V) :
    ρ₀ X d (induceTensor k H X e x) = induceTensor k H X (d * e) x := by
  rw [induceTensor_apply, induceTensor_apply, map_mul, Module.End.mul_apply]

theorem induceTensor_balanced (d : B) (h : H) (x : X.V) :
    induceTensor k H X (d * (ι₀) h) x = induceTensor k H X d (X.ρ h x) := by
  rw [induceTensor_apply, induceTensor_apply, map_mul, Module.End.mul_apply, (η₀ X).comm]
  rfl

theorem induceTensor_dual (f : A) (x : X.V) :
    induceTensor k H X ((j₀) f) x = (c) X (f ⊗ₜ[k] x) :=
  (coadjoint_tmul k H X f x).symm

/-- GHS Proposition 4.7 in universal form. This exhibits the free central
module as the tensor product over H with the double. -/
theorem induction_balanced {E : Type*} [AddCommGroup E] [Module k E]
    (p : (B) →ₗ[k] X.V →ₗ[k] E)
    (hp : ∀ (d : B) (h : H) (x : X.V), p (d * (ι₀) h) x = p d (X.ρ h x)) :
    ∃! t : (Z X).1.V →ₗ[k] E, ∀ (d : B) (x : X.V),
      t (induceTensor k H X d x) = p d x := by
  let t := TensorProduct.lift (p.comp (j₀).toLinearMap) ∘ₗ ((c) X).symm.toLinearMap
  have ht (f : A) (x : X.V) : t ((c) X (f ⊗ₜ[k] x)) = p ((j₀) f) x := by
    simp only [t, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      TensorProduct.lift.tmul]
    rfl
  refine ⟨t, ?_, ?_⟩
  · intro d x
    obtain ⟨z, rfl⟩ := (doubleSpace k H).surjective d
    induction z with
    | tmul f h =>
      rw [doubleSpace_tmul, hp, induceTensor_balanced, induceTensor_dual, ht]
    | add s u hs hu =>
      rw [map_add, map_add, LinearMap.add_apply, map_add, hs, hu, map_add, LinearMap.add_apply]
  · intro g hg
    apply LinearMap.ext
    intro z
    obtain ⟨w, rfl⟩ := ((c) X).surjective z
    induction w with
    | tmul f x => rw [ht, ← induceTensor_dual, hg]
    | add s u hs hu => rw [map_add, map_add, map_add, hs, hu]

end CatLib.DavydovYetter.Hopf
