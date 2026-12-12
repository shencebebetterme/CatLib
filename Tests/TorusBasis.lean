import CatLib.TQFT.TorusBasis

/-! The unpunctured torus has one basis vector per simple, over a split field. -/

open CategoryTheory CatLib CatLib.ModularFunctor
open scoped Classical
noncomputable section

variable (k : Type*) [Field k] (C : Type*) [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)]

example (split : IsSplit k C) (i : SimpleClass C) :
    torusCoordinatesOfSplit k C split (torusState k C i) = Pi.single i 1 :=
  torusCoordinatesOfSplit_state k C split i

variable [IsAlgClosed k]

example : block k C 1 [] ≃ₗ[k] (SimpleClass C → k) := torusCoordinates k C

example (i : SimpleClass C) :
    torusCoordinates k C (torusBasis k C i) = Pi.single i 1 := by
  rw [torusBasis_apply, ← torusCoordinates_symm_single, LinearEquiv.apply_symm_apply]

example : Module.finrank k (block k C 1 []) = Fintype.card (SimpleClass C) :=
  torus_finrank k C

#print axioms CatLib.ModularFunctor.handleSewing_cup
#print axioms CatLib.ModularFunctor.cupLine_one
#print axioms CatLib.ModularFunctor.torusCoordinatesOfSplit_state
#print axioms CatLib.ModularFunctor.torusCoordinates_symm_single
#print axioms CatLib.ModularFunctor.torusBasis_apply
#print axioms CatLib.ModularFunctor.torus_finrank
