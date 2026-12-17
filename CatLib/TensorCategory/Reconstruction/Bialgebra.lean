/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:19:08 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.TripleComparison
public import CatLib.TensorCategory.Reconstruction.Counit
public import Mathlib.RingTheory.Bialgebra.Basic

/-! # The bialgebra of a fiber functor

EGNO 5.2.1. On the given algebra of natural endomorphisms, the coproduct
and counit are unital algebra homomorphisms. The only conditions needed
on the underlying linear functor here are left exactness and finiteness
of the fibers. Faithfulness and right exactness enter the equivalence
of categories in Theorem 5.2.3.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiberEnd
open CategoryTheory Limits
open scoped TensorProduct

universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
    [FiniteAbelianCategory k C] [MonoidalCategory C] (F : C ⥤ ModuleCat.{w} k) [F.Monoidal]

section LeftExact
variable [F.Additive] [F.Linear k] [PreservesFiniteLimits F] [∀ X, FiniteDimensional k (F.obj X)]

/-- The reconstructed bialgebra, with its original multiplication by composition.
Use `letI := FiberEnd.bialgebra k F` to put this structure on `End F`. -/
@[instance_reducible] def bialgebra : Bialgebra k (End F) :=
  .ofAlgHom (comul k F) (counit k F) (coassoc k F)
    (rTensor_counit_comul k F) (lTensor_counit_comul k F)

attribute [local instance] bialgebra

/-- The reconstructed coproduct is the algebra map obtained by conjugating
with the tensorator and applying the inverse external endomorphism equivalence. -/
theorem comulAlgHom_eq : Bialgebra.comulAlgHom k (End F) = comul k F := rfl

/-- The reconstructed counit is evaluation at the tensor unit. -/
theorem counitAlgHom_eq : Bialgebra.counitAlgHom k (End F) = counit k F := rfl

end LeftExact

/-- EGNO 5.2.1 for the fiber functor of Definition 5.1.1. -/
@[instance_reducible] def ofFiberFunctor (h : IsFiberFunctor k F) : Bialgebra k (End F) := by
  let := h.linear
  let := h.preservesFiniteLimits
  let := h.finite
  let := F.additive_of_preserves_binary_products
  exact bialgebra k F

/-- Finiteness of the source ensures finite dimensionality of the algebra
in the reconstruction theorem. -/
theorem finite_of_fiberFunctor (h : IsFiberFunctor k F) : FiniteDimensional k (End F) := by
  let := h.linear
  let := h.preservesFiniteLimits
  let := h.finite
  let := F.additive_of_preserves_binary_products
  exact finiteDimensional k F

end CatLib.FiberEnd
