/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 02:21:31 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteAntipode
public import CatLib.HopfAlgebra.FiniteModuleRep.InverseDual

/-! # Rigidity for finite-dimensional Hopf algebras

Finite dimensionality gives a bijective antipode in every characteristic.
Use this choice locally when a calculation needs both duals, keeping the
right dual already defined for representations of an arbitrary Hopf algebra.
-/

@[expose] public section
namespace CatLib.FiniteModuleRep
open CategoryTheory

/-- The standard duals of finite-dimensional modules over a finite-dimensional
Hopf algebra form a rigid category. -/
@[instance_reducible] noncomputable def finiteRigid {k H : Type*} [Field k] [Ring H]
    [HopfAlgebra k H] [FiniteDimensional k H] : RigidCategory (FiniteModuleRep k H) :=
  rigidCategory (finite_antipode_bijective k H)

end CatLib.FiniteModuleRep
