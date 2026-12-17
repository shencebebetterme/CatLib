/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankTwo.SphericalCover.SphericalCoverDimensionsDescent
public import CatLib.Classification.RankTwo.Pivotal.SphericalClassification
public import CatLib.Models.RankTwo.Realizations

/-! # The rank-two classification

Theorem 1.1 of the rank-two paper. The coefficient in the unique nonunit
fusion rule is zero or one. The pointed and Fibonacci examples in
`Realizations` supply both possibilities over the complex numbers.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankTwo
open CatLib CategoryTheory

section
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- In any based presentation of an arbitrary rank-two complex fusion
category, X² = 1 or X² = 1 + X. -/
theorem Presentation.coefficient_le_one (P : Presentation ℂ C) (hr : Fintype.card (SimpleClass C) = 2) :
    P.n ≤ 1 :=
  (P.spherical_iff_coefficient_le_one hr).mp (SphericalCover.rankTwo_admits_spherical hr)

end

section
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- Palcoux, Theorem 1.1 (Ostrik). Every complex fusion category of rank two
has the pointed or Fibonacci Grothendieck ring, preserving its simple basis. -/
theorem classification (hr : Fintype.card (SimpleClass C) = 2) :
    ∃ x : SimpleClass C, x ≠ fusionUnitClass ℂ ∧
      ((∃ f : K 0 ≃+* GrothendieckRing C, f QuadraticAlgebra.omega = GrothendieckRing.of x.rep) ∨
       (∃ f : K 1 ≃+* GrothendieckRing C, f QuadraticAlgebra.omega = GrothendieckRing.of x.rep)) := by
  obtain ⟨P⟩ := nonempty_presentation ℂ C hr
  have bound := P.coefficient_le_one hr
  refine ⟨P.x, P.ne_unit, ?_⟩
  have realize (m : ℕ) (h : P.n = m) :
      ∃ f : K m ≃+* GrothendieckRing C, f QuadraticAlgebra.omega = GrothendieckRing.of P.x.rep :=
    h ▸ ⟨P.ringEquiv, P.generator⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bound with h | h
  · exact Or.inl (realize 0 h)
  · exact Or.inr (realize 1 h)

/-- The two realized based rings are distinct. -/
theorem pointed_fibonacci_distinct (f : K 0 ≃+* K 1) : f QuadraticAlgebra.omega ≠ QuadraticAlgebra.omega := by
  intro he
  exact Nat.zero_ne_one (coefficient_eq_of_based_equiv f he)

end

end CatLib.RankTwo
