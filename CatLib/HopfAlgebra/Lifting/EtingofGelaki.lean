/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:29:33 +08:00
-/
module

public import CatLib.HopfAlgebra.Lifting.BialgebraLift
public import CatLib.HopfAlgebra.Lifting.MatrixReduction
public import Mathlib.RingTheory.WittVector.Complete

/-! # Semisimple and cosemisimple Hopf algebras in arbitrary characteristic

This proves EGNO 9.16.2 by the algebraic lifting argument of Etingof
and Gelaki, *On finite-dimensional semisimple and cosemisimple Hopf
algebras in positive characteristic*, Theorems 2.1(i) and 3.1.

After passing to an algebraic closure the underlying multiplication
lifts by the Artin–Wedderburn decomposition. The preceding modules lift
the coproduct and counit to the Witt ring. The resulting bialgebra
admits an antipode by the convolution determinant argument. Passing to
the generic fiber and descending the involutivity identity gives the
claim over the original field.
-/

@[expose] public section
noncomputable section
namespace CatLib
open Module HopfAlgebra HopfLifting
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

universe u v
variable {k : Type u} [Field k] {H : Type v} [Ring H] [HopfAlgebra k H]
  [FiniteDimensional k H] [IsSemisimpleRing H]

/-- Existence of the finite free Witt bialgebra lift over an
algebraically closed field of positive characteristic. -/
theorem hasWittBialgebraLift (p : ℕ) [Fact p.Prime] [CharP k p] [IsAlgClosed k]
    (co : IsCosemisimpleCoalgebra k H) : HasWittBialgebraLift p k H := by
  let π : WittVector p k →+* k := WittVector.constantCoeff
  let := π.toAlgebra
  have h : Residue π (p : WittVector p k) := by
    refine ⟨WittVector.constantCoeff_surjective p, fun x => ?_⟩
    change x ∈ RingHom.ker (WittVector.constantCoeff : WittVector p k →+* k) ↔ _
    rw [WittVector.ker_constantCoeff,Ideal.mem_span_singleton]
    rfl
  obtain ⟨A, _, _, r, one, hr⟩ := algebraLift π H
  exact bialgebraLift h (WittVector.irreducible p (k := k)).ne_zero hr one co

namespace IntegralPairing

/-- EGNO Theorem 9.16.2. Neither a restriction on the characteristic
nor a splitting hypothesis on the field is required. -/
theorem antipode_sq_and_finrank (co : IsCosemisimpleCoalgebra k H) :
    antipode k (A := H) ^ 2 = 1 ∧ (finrank k H : k) ≠ 0 := by
  apply antipode_sq_and_finrank_of_geometric_lifting co
  intro p _ K _ _ _ D _ _ _ _ hD
  exact hasWittBialgebraLift p hD

omit [IsSemisimpleRing H] in
/-- Etingof–Gelaki, Corollary 3.2(i). -/
theorem semisimple_pair_iff :
    IsSemisimpleRing H ∧ IsCosemisimpleCoalgebra k H ↔
      antipode k (A := H) ^ 2 = 1 ∧ (finrank k H : k) ≠ 0 := by
  constructor
  · rintro ⟨_,co⟩
    exact antipode_sq_and_finrank co
  · rintro ⟨inv,nz⟩
    rwa [larson_radford,inv,LinearMap.trace_one]

end IntegralPairing
end CatLib
