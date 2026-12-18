/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 18:07:22 +08:00
-/
module

public import CatLib.HopfAlgebra.Exponent.Center
public import CatLib.HopfAlgebra.FiniteModuleRep.TwistEquivalence
public import CatLib.HopfAlgebra.Quantum.TwistHopfAlgebra

/-! # Twist invariance of the exponent -/

@[expose] public section
noncomputable section
namespace CatLib.HopfExponent
open HopfAlgebra Coalgebra WithConv QuantumDouble
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

universe u
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
    {J : (H ⊗[k] H)ˣ} (hJ : IsBialgebraTwist k J)

/-- A twist preserves every uniform unipotence bound on the monodromy. -/
theorem twist_test (n m : ℕ) :
    letI := TwistedBy.hopfAlgebra hJ
    letI : FiniteDimensional k (TwistedBy J) := inferInstanceAs (FiniteDimensional k H)
    (monodromy k H ^ n - 1)^m = 0 ↔ (monodromy k (TwistedBy J) ^ n - 1)^m = 0 := by
  let := TwistedBy.hopfAlgebra hJ
  let : FiniteDimensional k (TwistedBy J) := inferInstanceAs (FiniteDimensional k H)
  let := FiniteModuleRep.retagMonoidal J hJ
  exact tensor_invariant k (FiniteModuleRep.retagEquivalence J).functor n m

/-- Etingof–Gelaki Theorem 3.3. -/
theorem twist :
    letI := TwistedBy.hopfAlgebra hJ
    letI : FiniteDimensional k (TwistedBy J) := inferInstanceAs (FiniteDimensional k H)
    exponent k (TwistedBy J) = exponent k H := by
  let := TwistedBy.hopfAlgebra hJ
  let : FiniteDimensional k (TwistedBy J) := inferInstanceAs (FiniteDimensional k H)
  let := FiniteModuleRep.retagMonoidal J hJ
  exact (exponent_invariant k (FiniteModuleRep.retagEquivalence J).functor).symm

end CatLib.HopfExponent
