/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 20:39:09 +08:00
-/
module

import CatLib.CategoryTheory.Monoidal.ReverseFunctor
public import CatLib.HopfAlgebra.QuantumDouble.Retraction
public import CatLib.TensorCategory.RelativeSequence.Ordinary.Square

/-! # The exact sequence and dual factorization of a cocommutative double -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumDouble
open Coalgebra HopfAlgebra WithConv CategoryTheory FiniteModuleRep
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4600

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "D" => WithConv (Module.Dual k H)
attribute [local instance] dualCopHopfAlgebra
attribute [local instance] Standard.tensor Standard.finDual
variable [IsCocomm k H] [IsAlgClosed k]

local notation "I₀" => restrict k (retraction k H).toAlgHom
local notation "F₀" => restrict k (dualInclusion k H).toAlgHom

/-- Inflation along the retraction and restriction to the dual give the
ordinary exact sequence of Basak–Gelaki, Example 5.8. -/
theorem double_sequence : TensorExactSequence (I₀) (F₀) := by
  apply Standard.sequence (retraction k H) (dualInclusion k H)
    (retraction_surjective k H) (dualInclusion_injective k H) (retraction_dual k H)
  rw [finrank_presented,(WithConv.linearEquiv k (Module.Dual k H)).finrank_eq,
    Subspace.dual_finrank_eq,pow_two]

/-- The two factors of the dual at Rep(H*cop) are both Rep(H*).
The first uses the tensor flip and the second uses the antipode. -/
theorem double_factorization :
    letI := restrictMonoidal k (dualInclusion k H)
    letI := Standard.tensor_restrict (dualInclusion k H)
    Standard.DualSquare k H (F₀) := by
  let := restrictMonoidal k (retraction k H)
  let := restrictMonoidal k (dualInclusion k H)
  let := Standard.tensor_restrict (retraction k H)
  let := Standard.tensor_restrict (dualInclusion k H)
  have s := double_sequence k H
  have e := Standard.standard_iso (retraction k H) (dualInclusion k H) (retraction_dual k H) s
  -- Reverse the tensor equivalence for the ordinary dual, then undo
  -- the double reversal on the target.
  let E := (reversedEquivalence (cooppositeEquivalence k (Hopf.Dual k H))).trans
    (MonoidalOpposite.mopMopEquivalence _)
  let := E.inverseMonoidal
  let : E.symm.functor.Additive := ⟨by intros; rfl⟩
  let : E.symm.functor.Linear k := ⟨by intros; rfl⟩
  exact Standard.ordinary_square k H s e E.symm

end CatLib.QuantumDouble
