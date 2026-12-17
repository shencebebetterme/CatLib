/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:27:06 +08:00
-/
module

public import CatLib.FusionCategory.CentralizerTest
public import CatLib.Modular.NormalizedSymmetry

/-! # The row criterion for Müger centralizers (EGNO 8.20.5) -/

@[expose] public section
noncomputable section
open CategoryTheory CatLib.FusionCenter CatLib.BraidedFusionTrace
open scoped Classical
namespace CatLib.ClosedSimpleClasses

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] (S : ClosedSimpleClasses k C)
    [Fintype (SimpleClass C)] (ψ : 𝟭 C ≅ doubleDual C)

/-- The squared norms weight the second, summation index of the row. -/
def weightedRow (V : C) : k :=
  ∑ y : S.Label, squaredNormOfIso k (ψ.app y.val.rep) * normalizedS k ψ V y.val.rep

/-- For the mixed-trace normalization the two weighted sums agree exactly. -/
theorem weightedRow_eq_column (V : C) [Simple V] :
    S.weightedRow ψ V = S.weightedColumn ψ V := by
  unfold weightedRow weightedColumn
  exact Finset.sum_congr rfl fun y _ => congrArg (_ * ·) (normalizedS_comm k ψ V y.val.rep)

/-- The weighted row vanishes at every simple outside the centralizer. -/
theorem weightedRow_eq_zero_of_not_centralizes {V : C} [Simple V]
    (hV : ¬ ∀ U : S.Category, Centralizes U.obj V) : S.weightedRow ψ V = 0 := by
  rw [S.weightedRow_eq_column]
  exact S.weightedColumn_eq_zero_of_not_centralizes ψ hV

/-- In characteristic zero the weighted row vanishes exactly outside the centralizer. -/
theorem weightedRow_eq_zero_iff [CharZero k] (V : C) [Simple V] :
    S.weightedRow ψ V = 0 ↔ ¬ ∀ U : S.Category, Centralizes U.obj V := by
  rw [S.weightedRow_eq_column, S.weightedColumn_eq_zero_iff]

end CatLib.ClosedSimpleClasses
