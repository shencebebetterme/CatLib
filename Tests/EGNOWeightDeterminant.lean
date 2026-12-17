/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:03:19 +08:00
-/
import CatLib.RepresentationTheory.Projective.WeightDeterminant

open CatLib.ProjectiveRep

example {E k : Type*} [Group E] [Finite E] [Field k]
    {G A K : Subgroup E} {χ : E → kˣ} {D : Type*} [Ring D] [Algebra k D]
    (M : WeightModel G A χ D) (w : InvariantWeight G A χ) (ak : A ≤ K) (kg : K ≤ G)
    (exp : ∀ b ∈ K, b ^ 2 ∈ A) (u v : Dˣ)
    (hu : (u : D) ∈ M.space K) (hv : (v : D) ∈ M.space K)
    {c : k} (eq : (u : D) * (v : D) = c • ((v : D) * (u : D)))
    {m : ℕ} (odd : Odd m) (pow : c ^ m = 1) : c = 1 :=
  M.scalar_of_odd w ak kg exp u v hu hv eq odd pow

#print axioms WeightModel.finrank_space
#print axioms WeightModel.scalar_pow_relIndex
#print axioms WeightModel.scalar_of_odd
