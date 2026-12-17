/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.QuadraticRealization
public import CatLib.FusionCategory.Grothendieck.TableRealization
public import CatLib.FusionCategory.FusionChannels.RecouplingTable
public import CatLib.Models.GradedVec.GroupTable
public import CatLib.Models.RankTwo.Tables
public import CatLib.Models.Fibonacci.Category
public import CatLib.Models.GradedVec.Categories
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic
public import CatLib.Models.GradedVec.Fusion
public import CatLib.Models.Fibonacci.Fusion

/-! # The realizations of the two rank-two rings

The equivalences below identify the integral generator with the class of a homogeneous
line in complex parity-graded spaces and with the class of the Fibonacci simple, respectively.
-/

-- Higher-rank constructions import these models before any classification theorem.
assert_not_exists CatLib.RankTwo.classification CatLib.RankThree.grothendieck_ring_classification

@[expose] public section

namespace CatLib.RankTwo

open CatLib CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts

/-- The parity lines, numbered by the exponents of the cyclic group of order two. -/
def parityLabels : Fin 2 ≃ Multiplicative (ZMod 2) := (ZMod.finEquiv 2).toEquiv

/-- Parity addition gives the numbered table with nonunit coefficient zero. -/
theorem parity_categoryTable :
    categoryTable ℂ (parityLabels.trans (GradedVec.simpleClassEquiv ℂ)) = table 0 := by
  rw [gradedVec_categoryTable]
  exact funext₃ (by decide)

/-- The parity-graded category as a realization of the two-element group table. -/
noncomputable def parityModel : FusionTable.Realization ℂ (table_laws 0) :=
  FusionTable.Realization.ofTable ℂ _ _ _ parity_categoryTable

/-- Number the vacuum by zero and the Fibonacci simple τ by one. -/
def fibonacciLabels : Fin 2 ≃ Fibonacci.Label where
  toFun := ![.vacuum, .tau]
  invFun
    | .vacuum => 0
    | .tau => 1
  left_inv i := by fin_cases i <;> rfl
  right_inv a := by cases a <;> rfl

/-- The Fibonacci category has precisely the coefficients of the table with τ² = 1 + τ. -/
theorem fibonacci_categoryTable :
    categoryTable (C := Fibonacci.Category) ℂ
      (fibonacciLabels.trans (GradedVec.simpleClassEquiv ℂ)) = table 1 := by
  rw [recoupling_categoryTable Fibonacci.recoupling]
  exact funext₃ (by decide)

/-- The Fibonacci category as a realization of its numbered based ring. -/
noncomputable def fibonacciModel : FusionTable.Realization ℂ (table_laws 1) :=
  FusionTable.Realization.ofTable ℂ _ _ _ fibonacci_categoryTable

/-- The simple classes of complex parity-graded vector spaces have rank two. -/
theorem parity_rank : Nat.card (SimpleClass (GradedVec ℂ (Multiplicative (ZMod 2)))) = 2 := by
  rw [← Nat.card_congr (GradedVec.simpleClassEquiv ℂ)]
  change Nat.card (ZMod 2) = _
  simp

/-- Complex parity-graded vector spaces realize `K₀`, with generator the odd line. -/
theorem parity_realization :
    ∃ f : K 0 ≃+* GrothendieckRing (GradedVec ℂ (Multiplicative (ZMod 2))),
      f QuadraticAlgebra.omega = GrothendieckRing.of (GradedVec.line ℂ (Multiplicative.ofAdd (1 : ZMod 2))) := by
  let G := Multiplicative (ZMod 2)
  let a : G := Multiplicative.ofAdd 1
  let E : G ≃ SimpleClass (GradedVec ℂ G) := GradedVec.simpleClassEquiv ℂ
  let := Fintype.ofEquiv G E
  let : Simple (𝟙_ (GradedVec ℂ G)) := FusionCategory.simpleUnit ℂ
  have h0 : E 1 = fusionUnitClass ℂ := SimpleClass.of_eq_iff.mpr ⟨GradedVec.lineUnitIso ℂ G⟩
  have h1 : E a = SimpleClass.of (GradedVec.line ℂ a) := rfl
  refine realization_of_simple_square ℂ (GradedVec ℂ G) (GradedVec.line ℂ a) 0 ?_ ?_ ?_
  · rw [← h0, ← h1]; exact fun h => (by decide : a ≠ 1) (E.injective h)
  · intro i
    obtain ⟨g, rfl⟩ := E.surjective i
    rw [← h0, ← h1]
    have hg : g = 1 ∨ g = a := by revert g; decide
    exact hg.imp (congrArg E) (congrArg E)
  · rw [← GrothendieckRing.of_tensor, GrothendieckRing.of_iso (GradedVec.lineTensorIso ℂ a a),
      show a * a = 1 by decide, GrothendieckRing.of_iso (GradedVec.lineUnitIso ℂ G)]
    simp

/-- The simple classes of the Fibonacci fusion category have rank two. -/
theorem fibonacci_rank : Nat.card (SimpleClass Fibonacci.Category) = 2 := by
  let E : Fibonacci.Label ≃ SimpleClass Fibonacci.Category := GradedVec.simpleClassEquiv ℂ
  rw [← Nat.card_congr E, Nat.card_eq_fintype_card]
  decide

/-- The Fibonacci category realizes `K₁`, with generator the simple object `τ`. -/
theorem fibonacci_realization :
    ∃ f : K 1 ≃+* GrothendieckRing Fibonacci.Category,
      f QuadraticAlgebra.omega = GrothendieckRing.of Fibonacci.tauLine := by
  let E : Fibonacci.Label ≃ SimpleClass Fibonacci.Category := GradedVec.simpleClassEquiv ℂ
  let := Fintype.ofEquiv Fibonacci.Label E
  let : Simple Fibonacci.tauLine := GradedVec.simple_line ℂ Fibonacci.Label.tau
  have h0 : E .vacuum = fusionUnitClass ℂ := rfl
  have h1 : E .tau = SimpleClass.of Fibonacci.tauLine := rfl
  refine realization_of_simple_square ℂ Fibonacci.Category Fibonacci.tauLine 1 ?_ ?_ ?_
  · rw [← h0, ← h1]; exact fun h => (by decide : Fibonacci.Label.tau ≠ .vacuum) (E.injective h)
  · intro i
    obtain ⟨a, rfl⟩ := E.surjective i
    cases a
    · exact Or.inl h0
    · exact Or.inr h1
  · rw [← GrothendieckRing.of_tensor, GrothendieckRing.of_iso Fibonacci.tauTensorTau]
    have h := GrothendieckRing.of_shortExact _
      (ShortComplex.Splitting.ofHasBinaryBiproduct (𝟙_ Fibonacci.Category) Fibonacci.tauLine).shortExact
    simpa only [GrothendieckRing.of_unit, Nat.cast_one, one_smul] using h

end CatLib.RankTwo
