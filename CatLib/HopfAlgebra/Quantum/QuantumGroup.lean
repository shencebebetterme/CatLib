/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.TensorCategory.Laws
public import CatLib.TensorCategory.Prerequisites
public import CatLib.HopfAlgebra.Coalgebra
public import CatLib.HopfAlgebra.FiniteBialgebraPrimitives
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot
public import Mathlib.RingTheory.Bialgebra.TensorProduct

/-! # Presentations and twists -/

@[expose] public section
namespace CatLib

/-- Four generators present the algebra in EGNO 5.6.1. The generator `Kinv`
represents the inverse of `K`. -/
inductive QuantumSL2Generator
  | E | F | K | Kinv
  deriving DecidableEq

namespace QuantumSL2Generator

variable {k : Type*} [Field k]

local notation "ι" => FreeAlgebra.ι k (X := QuantumSL2Generator)

/-- The relations of the Drinfeld–Jimbo algebra at `q`. The last relation
uses the commutator EF − FE in the free associative algebra. -/
inductive Relation (q : kˣ) : FreeAlgebra k QuantumSL2Generator → FreeAlgebra k QuantumSL2Generator → Prop
  | inv_right : Relation q (ι K * ι Kinv) 1
  | inv_left : Relation q (ι Kinv * ι K) 1
  | conjugate_E : Relation q (ι K * ι E * ι Kinv) ((q : k)^2 • ι E)
  | conjugate_F : Relation q (ι K * ι F * ι Kinv) (((q : k)⁻¹)^2 • ι F)
  | commutator : Relation q (ι E * ι F - ι F * ι E) (((q : k) - (q : k)⁻¹)⁻¹ • (ι K - ι Kinv))

end QuantumSL2Generator

/-- The underlying associative algebra of U_q(sl₂) is the quotient of the
free algebra by the defining relations. EGNO uses this presentation for `q ≠ ±1`. -/
abbrev QuantumSL2 {k : Type*} [Field k] (q : kˣ) :=
  RingQuot (QuantumSL2Generator.Relation q)

open TensorProduct Coalgebra

/-- A normalized bialgebra twist `J` is a unit in `H ⊗ H` with trivial left
and right partial counits. Both sides of its cocycle equation are compared in
`H ⊗ (H ⊗ H)` by the tensor associator. -/
structure IsBialgebraTwist (k : Type*) [Field k] {H : Type*} [Ring H] [Bialgebra k H]
    (J : (H ⊗[k] H)ˣ) : Prop where
  counit_left : TensorProduct.lid k H ((Coalgebra.counit (R := k)).rTensor H J.val) = 1
  counit_right : TensorProduct.rid k H ((Coalgebra.counit (R := k)).lTensor H J.val) = 1
  cocycle : (Coalgebra.comul (R := k)).lTensor H J.val * ((1 : H) ⊗ₜ[k] J.val) =
    TensorProduct.assoc k H H H ((Coalgebra.comul (R := k)).rTensor H J.val * (J.val ⊗ₜ[k] (1 : H)))

/-- Formulation of EGNO 5.3.15. The proof over every field is
`CatLib.finite_antipode_bijective` in `CatLib.HopfAlgebra.FiniteAntipode`. -/
def finiteAntipodeStatement (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] : Prop := HasBijectiveAntipode k H

/-- Formulation of Corollary 5.9.1. A primitive in a finite-dimensional bialgebra `H`
over a field of characteristic zero vanishes. -/
def finitePrimitiveStatement (k H : Type*) [Field k] [CharZero k] [Ring H] [Bialgebra k H]
    [FiniteDimensional k H] : Prop := ∀ x : H, Bialgebra.IsPrimitiveElem k x → x = 0

/-- The finite-dimensional primitive-element theorem in its bundled formulation. -/
theorem finitePrimitiveStatement_proof (k H : Type*) [Field k] [CharZero k] [Ring H] [Bialgebra k H]
    [FiniteDimensional k H] : finitePrimitiveStatement k H := fun _ hx => finiteBialgebra_primitive_eq_zero hx

open CategoryTheory CategoryTheory.Limits

section PointedGeneration

attribute [local instance] Abelian.hasFiniteBiproducts

/-- Conjecture 5.11.10 for a fixed finite tensor category `C` over `k` of characteristic zero.
In a pointed category every object should be a subquotient of a finite sum of tensor
words in objects admitting a composition series of length two. -/
def pointedTensorGenerationConjecture (k : Type*) [Field k] [CharZero k]
    (C : Type*) [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C] [RigidCategory C]
    [MonoidalPreadditive C] [IsTensorCategory k C] [FiniteAbelianCategory k C] : Prop :=
  IsPointedTensorCategory (C := C) →
    TensorGeneratedBy fun X : C ↦ ∃ s : ObjectCompositionSeries X, s.length = 2

end PointedGeneration

end CatLib
