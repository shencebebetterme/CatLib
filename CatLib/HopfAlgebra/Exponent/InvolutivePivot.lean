/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 18:15:03 +08:00
-/
module
public import CatLib.HopfAlgebra.FiniteModuleRep.FiniteRigid

public import CatLib.HopfAlgebra.FiniteModuleRep.Pivot
public import Mathlib.RingTheory.HopfAlgebra.GroupLike
public import CatLib.HopfAlgebra.FiniteModuleRep.SemisimpleBlocks
public import CatLib.TensorCategory.Pivotal.PivotalDimension

/-! # The spherical pivot of an involutory semisimple Hopf algebra -/

@[expose] public section
noncomputable section
namespace CatLib.HopfExponent
open HopfAlgebra Coalgebra
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

open CategoryTheory MonoidalCategory FiniteModuleRep FusionCenter
universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
    [IsAlgClosed k] [IsSemisimpleRing H]
local notation "C" => FiniteModuleRep k H
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid
local instance : FusionCategory k (C) := semisimpleFusion k H

variable (h : (antipode k (A := H)) ^ 2 = 1)

def pivot : PivotalStructure (C) :=
  pivotalOfGroupLike (1 : Hˣ) (fun x => by
    have w : antipode k (antipode k x) = x := DFunLike.congr_fun h x
    simpa using w) .one

omit [FiniteDimensional k H] [IsAlgClosed k] [IsSemisimpleRing H] in
theorem pivot_trace (X : C) :
    ((pivot k H h).dim X).asHom.hom.hom (1 : k) = (Module.finrank k X.V : k) := by
  change (leftQuantumTrace ((pivot k H h).iso.hom.app X)).asHom.hom.hom (1 : k) = _
  rw [trace_bidualMap]
  have eq : bidualMap ((pivot k H h).iso.hom.app X) = 1 := by
    apply LinearMap.ext
    intro x
    change (Module.evalEquiv k X.V).symm (Module.evalEquiv k X.V (X.ρ 1 x)) = x
    rw [map_one, Module.End.one_apply, LinearEquiv.symm_apply_apply]
  rw [eq, LinearMap.trace_one]
  rfl

theorem pivot_dim (X : C) :
    pivotalDimension k (pivot k H h) X = (Module.finrank k X.V : k) := by
  let e := TensorCategory.unitEndEquiv (C) k
  have w := congrArg (fun t : End (𝟙_ (C)) => t.asHom.hom.hom (1 : k))
    (e.apply_symm_apply ((pivot k H h).dim X))
  change pivotalDimension k (pivot k H h) X * 1 =
    ((pivot k H h).dim X).asHom.hom.hom (1 : k) at w
  rw [mul_one, pivot_trace] at w
  exact w

theorem pivot_spherical : (pivot k H h).IsSpherical := by
  intro X
  apply (TensorCategory.unitEndEquiv (C) k).symm.injective
  change pivotalDimension k (pivot k H h) X = pivotalDimension k (pivot k H h) (Xᘁ : C)
  rw [pivot_dim, pivot_dim]
  exact congrArg Nat.cast (Subspace.dual_finrank_eq (K := k) (V := X.V)).symm

end CatLib.HopfExponent
