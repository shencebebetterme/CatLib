/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:32:28 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.ExtInterchange
public import CatLib.HopfAlgebra.ModuleRep.Exact
public import Mathlib.RingTheory.FiniteType

/-! # Cohomology algebras of bialgebras

The tensor action on self-extensions is graded central, including on
modules of infinite dimension. This gives the sign rule in quantum-topology
R1535 and R1536 independently of the finite generation questions.
-/

@[expose] public section
noncomputable section
namespace CatLib.HopfCohomology
open CategoryTheory CategoryTheory.Abelian MonoidalCategory YonedaAlgebra
open scoped ModuleCat
set_option backward.isDefEq.respectTransparency false

universe u v
variable (k : Type u) (H : Type v) [Field k] [Ring H] [Bialgebra k H] [Small.{u} H]

/-- The one-dimensional representation via the counit. -/
abbrev trivial : ModuleCat.{u} H := 𝟙_ (ModuleRep.Diagonal k H)

/-- Cohomology with trivial coefficients, with the Yoneda product. -/
abbrev CohomologyAlgebra := YonedaAlgebra (trivial k H)

variable {H}

/-- Tensor cohomology classes with the identity of the coefficient module. -/
def extAction (M : ModuleCat.{u} H) : CohomologyAlgebra k H →ₐ[k] YonedaAlgebra M :=
  action k (C := ModuleRep.Diagonal k H) M

theorem extAction_mul_of (M : ModuleCat.{u} H) {i j : ℕ}
    (a : Ext (trivial k H) (trivial k H) i) (v : Ext M M j) :
    extAction k M (of i a) * of j v =
      (-1 : k) ^ (i * j) • (of j v * extAction k M (of i a)) :=
  action_mul_of k (C := ModuleRep.Diagonal k H) M a v

theorem graded_commutative {i j : ℕ} (a : Ext (trivial k H) (trivial k H) i)
    (b : Ext (trivial k H) (trivial k H) j) :
    of i a * of j b = (-1 : k) ^ (i * j) • (of j b * of i a) :=
  YonedaAlgebra.graded_commutative k (C := ModuleRep.Diagonal k H) a b

/-- Finite generation of the ring and all coefficient modules, with explicit generators. -/
structure FiniteGeneration (k : Type u) (H : Type v) [Field k] [Ring H] [Bialgebra k H]
    [Small.{u} H] : Prop where
  finiteType : Algebra.FiniteType k (CohomologyAlgebra k H)
  exists_generators (M : ModuleCat.{u} H) [FiniteDimensional k M] :
    ∃ (n : ℕ) (g : Fin n → YonedaAlgebra M), ∀ x : YonedaAlgebra M,
      ∃ a : Fin n → CohomologyAlgebra k H, x = ∑ i, extAction k M (a i) * g i

end CatLib.HopfCohomology
