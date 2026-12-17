/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:08:20 +08:00
-/
import CatLib.RepresentationTheory.Projective.WeightOrthogonal

open CatLib.ProjectiveRep Subgroup
open scoped commutatorElement

variable {E k : Type*} [Group E] [Field k] {G A K B C : Subgroup E} {χ : E → kˣ}
  {D : Type*} [Ring D] [Algebra k D]

example (M : WeightModel G A χ D) (kg : K ≤ G) (ab : ⁅K,K⁆ ≤ A) (bk : B ≤ K) (ck : C ≤ K)
    (orth : ∀ c ∈ C, ∀ b ∈ B, χ ⁅c,b⁆ = 1)
    (join : B ⊔ C = K) {x : E}
    (nx : x ∈ normalizer (B : Set E)) (ny : x ∈ normalizer (C : Set E))
    {u v : Dˣ} (i : M.Implements B x u) (j : M.Implements C x v) :
    M.Implements K x (u*v) ∧ Commute (u : D) (v : D) :=
  ⟨M.implements_orthogonal kg ab bk ck orth join nx ny i j,
    M.commute_orthogonal kg ab bk ck orth i.mem j.mem⟩

#print axioms WeightModel.intertwines_sup
#print axioms WeightModel.commute_orthogonal
#print axioms WeightModel.implements_orthogonal
