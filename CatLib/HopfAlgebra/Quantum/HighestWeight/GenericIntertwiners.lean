/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 13:44:06 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.HighestWeight.GenericSpecialization
public import CatLib.HopfAlgebra.Quantum.WeightModule

/-! # Integral weight preservation at a generic parameter

An intertwiner commutes with each toral generator. A nonzero matrix entry
therefore identifies its two torus eigenvalues at every node. When the
parameter has infinite order, these equalities recover the entire degree.
-/

@[expose] public section
namespace CatLib.QuantumGroup.Lusztig
open CategoryTheory
universe u

/-- Every intertwiner of specialized representations preserves integral degrees
when the torus separates integral weights. -/
theorem WeightBasis.preserves_of_generic {k ι α β : Type*} [Field k] {D : Datum k ι}
    {X Y : FiniteModuleRep k (Specialized D)} (p : WeightBasis D X α)
    (q : WeightBasis D Y β) (hq : ¬ IsOfFinOrder D.q) (f : X ⟶ Y) :
    p.Preserves q f := by
  let := q.basis.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 k Y.V)
  intro a b h
  funext i
  apply D.generic_weight_injective hq i
  apply mul_right_cancel₀ h
  rw [← q.torus_coord, ← f.comm, p.toral a i, map_smul, map_smul,
    Finsupp.smul_apply, smul_eq_mul]

/-- At a generic parameter the faithful functor forgetting the grading is full. -/
theorem WeightModule.forget_full_of_generic {k ι : Type u} [Field k] (D : Datum k ι)
    (hq : ¬ IsOfFinOrder D.q) : (WeightModule.forget D).Full where
  map_surjective {X Y} f :=
    ⟨WeightModule.homMk f (X.p.preserves_of_generic Y.p hq f), rfl⟩

end CatLib.QuantumGroup.Lusztig
