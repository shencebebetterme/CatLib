/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:06:06 +08:00
-/
import CatLib.RepresentationTheory.Projective.WeightSupplement

open CatLib.ProjectiveRep Subgroup
open scoped commutatorElement

example {E k : Type*} [Group E] [Finite E] [Field k]
    {G A K H : Subgroup E} {χ : E → kˣ} {D : Type*} [Ring D] [Algebra k D]
    (M : WeightModel G A χ D) {x : E} {u : Dˣ}
    (ak : A ≤ K) (kg : K ≤ G) (hg : H ≤ G)
    (nk : G ≤ normalizer (K : Set E)) (inter : K ⊓ H = A)
    (factor : ∀ g ∈ G, ∃ b ∈ K, ∃ h ∈ H, b * h = g)
    (ram : NoRegularCosets G A χ) (ord : (Nat.card G : k) ≠ 0)
    (hx : x ∈ H) (reg : RegularOver H A χ x) (impl : M.Implements K x u)
    (cen : ∀ y ∈ H, ⁅y, x⁆ ∈ A → Commute (M.ρ y) (u : D)) : x ∈ A :=
  M.mem_of_commuting_implementer ak kg hg nk inter factor ram ord hx reg impl cen

#print axioms WeightModel.trace_outside
#print axioms WeightModel.implements_commute
#print axioms WeightModel.mem_of_commuting_implementer
