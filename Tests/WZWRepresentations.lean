/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:12:23 +08:00
-/
import CatLib.Modular.WZW.Representations

open CatLib CatLib.WZW CategoryTheory MonoidalCategory
open QuantumGroup.Lusztig

noncomputable section

example (t : DynkinType) (k : ℕ) : TensorCategory ℂ (t.Representations k) :=
  t.representationCategory k

example (t : DynkinType) (k : ℕ) : MonoidalCategory (t.GradedRep k) := inferInstance

example (t : DynkinType) (k : ℕ) (X Y : t.GradedRep k) (i : Fin t.rank) :
    ∃ m : ℕ, ∀ n > m, ∀ s, (X ⊗ Y).obj.ρ (dp (t.quantumDatum k) s i n) = 0 :=
  t.dividedPowers_eventually_zero k (X ⊗ Y) i

#print axioms torus_dp
#print axioms hasWeight_dp
#print axioms Highest.tensor
#print axioms WeightBasis.tensor
#print axioms DynkinType.representationCategory
#print axioms DynkinType.ordinaryMonoidal
#print axioms DynkinType.dividedPowers_eventually_zero
