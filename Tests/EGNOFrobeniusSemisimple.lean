/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:17:08 +08:00
-/
import CatLib.HopfAlgebra.Weak.FrobeniusSemisimple

open CatLib

universe u v

example (k : Type u) (R : Type v) [Field k] [IsAlgClosed k] [Ring R] [Algebra k R]
    [IsSemisimpleRing R] [FiniteDimensional k R] : Nonempty (FrobeniusSystem k R) :=
  FrobeniusSystem.exists_of_semisimple k R

-- A two-dimensional simple module in characteristic two. Normalizing by
-- the dimension would require division by zero.
example (k : Type u) [Field k] [IsAlgClosed k] [CharP k 2] :
    Nonempty (FrobeniusSystem k (Matrix (Fin 2) (Fin 2) k)) := by
  obtain ⟨w, hw, hs⟩ := FrobeniusSystem.exists_weights k 2 (by decide)
  exact ⟨FrobeniusSystem.matrix w hw hs⟩

#print axioms FrobeniusSystem.exists_weights
#print axioms FrobeniusSystem.weightedTrace_mul_single
#print axioms FrobeniusSystem.weightedTrace_single_mul
#print axioms FrobeniusSystem.matrix
#print axioms FrobeniusSystem.pi
#print axioms FrobeniusSystem.ofAlgEquiv
#print axioms FrobeniusSystem.exists_of_semisimple
