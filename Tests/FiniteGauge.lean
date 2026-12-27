/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:44:05 +08:00
-/
import CatLib.TQFT.FiniteGauge
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! # Finite gauge theory, holonomy and normalization -/

open CatLib FiniteGauge CategoryTheory

variable (Γ : Type*) [Group Γ] (X : Type*) [TopologicalSpace X]

example : IsGroupoid (PrincipalBundle Γ X) := inferInstance

example (x : X) [LocallyPathConnectedSpace X] [PathConnectedSpace X]
    (P : PrincipalBundle Γ X) (e : P.proj ⁻¹' {x}) :
    Nonempty (Aut P ≃* Subgroup.centralizer (Set.range (P.holonomy e))) :=
  ⟨P.autEquivCentralizer e⟩

example [Finite Γ] [LocallyPathConnectedSpace X] [SimplyConnectedSpace X]
    (h : SemilocallySimplyConnected X) (x : X) :
    partitionFunction Γ X = 1 / (Nat.card Γ : ℚ) := by
  rw [partitionFunction_eq_card_div_card h x, Nat.card_unique, Nat.cast_one]

#print axioms CatLib.groupoidCardinality_congr
#print axioms CatLib.FiniteGauge.PrincipalBundle.autEquivCentralizer
#print axioms CatLib.FiniteGauge.PrincipalBundle.isoClassEquivConjClass
#print axioms CatLib.FiniteGauge.partitionFunction_charted
