/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:14:29 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorNerve.Second
public import CatLib.Algebra.Cosimplicial.Quotient
public import CatLib.CategoryTheory.Monoidal.Twisting.LinearKernel
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The second cohomology group of the identity
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorNerve
open CategoryTheory Category MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {I J K : Type*} [Preorder I] [Preorder J] [Preorder K]

open Diagram TensorReassociation Twisting SimplexCategory Simplicial
namespace Low
open CatLib.Cosimplicial
variable (C)

/-- Changing the bound on commutativity leaves the orbit set unchanged. -/
def identitySecond : hTwo (identity (ofMonoidal C)) ≃
    CohomologyGroup (aut_commutative_id C) (m := 1) (le_refl 2) :=
  (secondEquiv (𝟭 C)).trans (groupEquiv (aut_commutative_id C) (le_refl 2))

def identityCycle (x : twoCycles (ofMonoidal C)) :
    cycles (aut_commutative_id C) (le_refl 2) :=
  ⟨twoAut (𝟭 C) x.val, (cycle_two _ _).mpr x.property⟩

theorem identitySecond_apply (x : twoCycles (ofMonoidal C)) :
    identitySecond C (Twisting.classOf x) = QuotientGroup.mk (identityCycle C x) := rfl

theorem identityCycle_mul (x y : twoCycles (ofMonoidal C)) :
    identityCycle C (x * y) = identityCycle C x * identityCycle C y :=
  Subtype.ext (map_mul (twoAut (𝟭 C)) x.val y.val)

/-- The multiplication on second cohomology is composition of tensorators. -/
def identityGroup : hTwo (identity (ofMonoidal C)) ≃*
    CohomologyGroup (aut_commutative_id C) (m := 1) (le_refl 2) where
  toEquiv := identitySecond C
  map_mul' x y := by
    obtain ⟨a,rfl⟩ := toSecond_surjective (ofMonoidal C) x
    obtain ⟨b,rfl⟩ := toSecond_surjective (ofMonoidal C) y
    change identitySecond C (Twisting.classOf (a * b)) =
      identitySecond C (Twisting.classOf a) * identitySecond C (Twisting.classOf b)
    rw [identitySecond_apply, identitySecond_apply, identitySecond_apply, identityCycle_mul]
    rfl

/-- Cohomology as the kernel of forgetting the tensor constraint. -/
def kernelEquiv : CohomologyGroup (aut_commutative_id C) (m := 1) (le_refl 2) ≃*
    (TensorAut.forget (ofMonoidal C)).ker :=
  (identityGroup C).symm.trans (TensorAut.kernelEquiv _)

/-- The same kernel for linear functors. -/
def linearKernel (R : Type*) [Semiring R] [Preadditive C] [Linear R C] :
    CohomologyGroup (aut_commutative_id C) (m := 1) (le_refl 2) ≃*
      ((TensorAut.forget (ofMonoidal C)).subgroupComap (linearAut R (ofMonoidal C))).ker :=
  (identityGroup C).symm.trans (linearKernelEquiv R _)

end Low

end CatLib.TensorNerve
