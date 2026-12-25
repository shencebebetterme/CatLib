/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:00:02 +08:00
-/
module

public import CatLib.Algebra.Cosimplicial.Tangent.DegreeOne
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Quotient
public import Mathlib.Algebra.Lie.TransferInstance
public import Mathlib.LinearAlgebra.Isomorphisms


/-! # The Lie algebra of derivations and the central ideal of boundaries

Use the commutator Lie algebra in degree one and the actual homology
object of the alternating complex.
-/

@[expose] public section
noncomputable section
namespace CatLib.Cosimplicial.Tangent
open CategoryTheory SimplexCategory Simplicial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {R : Type*} [CommRing R]

variable {E : CosimplicialObject (AlgCat.{u} R)} (h : CommutativeTo 1 E)
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The subalgebra of derivations. -/
def derivations : LieSubalgebra R (E.obj ⦋1⦌) where
  toSubmodule := Z E 1
  lie_mem' {x y} hx hy := commutator_closed h ⟨x,hx⟩ ⟨y,hy⟩

theorem mem_derivations (x : E.obj ⦋1⦌) :
    x ∈ derivations h ↔ E.δ 0 x + E.δ 2 x = E.δ 1 x := one_cycle_iff x

/-- Map a derivation to its cohomology class. -/
def project : derivations h →ₗ[R] H E 1 := cls E 1

theorem project_surjective : Function.Surjective (project h) := cls_surjective E 1

theorem project_eq_zero (x : derivations h) :
    project h x = 0 ↔ ∃ a : E.obj ⦋0⦌, d E 0 a = x.val := cls_succ E 0 _

theorem central_ideal (x y : derivations h) (e : project h y = 0) : ⁅x,y⁆ = 0 := by
  obtain ⟨a,p⟩ := (project_eq_zero h y).mp e
  apply Subtype.ext
  change x.val * y.val - y.val * x.val = 0
  rw [← p, (boundary_central h a x.val).eq, sub_self]

/-- The Lie ideal of derivations induced by degree-zero elements. -/
def inner : LieIdeal R (derivations h) where
  toSubmodule := (project h).ker
  lie_mem {x y} p := by
    rw [central_ideal h x y p]
    exact Submodule.zero_mem _

/-- First cohomology is the quotient by this ideal. -/
def quotient : H E 1 ≃ₗ[R] (derivations h ⧸ inner h) :=
  ((project h).quotKerEquivOfSurjective (project_surjective h)).symm

/-- The Lie bracket on the homology object. -/
@[instance_reducible] def lieRing : LieRing (H E 1) := (quotient h).toAddEquiv.lieRing

@[instance_reducible] def lieAlgebra :
    letI := lieRing h
    LieAlgebra R (H E 1) := (quotient h).lieAlgebra

def lieEquiv :
    letI := lieRing h
    letI := lieAlgebra h
    H E 1 ≃ₗ⁅R⁆ (derivations h ⧸ inner h) :=
  LinearEquiv.lieEquiv R (quotient h)

theorem quotient_project (x : derivations h) :
    quotient h (project h x) = LieSubmodule.Quotient.mk x := by
  apply (quotient h).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem project_lie (x y : derivations h) :
    letI := lieRing h
    project h ⁅x,y⁆ = ⁅project h x,project h y⁆ := by
  let := lieRing h
  let := lieAlgebra h
  apply (lieEquiv h).injective
  rw [LieHom.map_lie]
  change quotient h (project h _) = ⁅quotient h (project h x), quotient h (project h y)⁆
  rw [quotient_project, quotient_project, quotient_project]
  rfl

end CatLib.Cosimplicial.Tangent
