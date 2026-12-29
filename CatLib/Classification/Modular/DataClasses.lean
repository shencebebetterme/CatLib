/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:17:10 +08:00
-/
module

public import CatLib.Classification.Modular.MatrixBijection
public import CatLib.Classification.Modular.LowRankCounts
public import CatLib.Classification.Modular.MatrixRealization

/-! # Exact counts of matrix classes through rank five

The permutation relating two pairs of matrices preserves the vacuum.
Both signs of dimensions are included when allowed by the ribbon axioms.
-/

@[expose] public section
namespace CatLib.RealizedMatrices
open ModularDatum

theorem card_rank_one : Nat.card (Classes 1) = 1 := by
  have hc : Fintype.card (Fin 1) = 1 := Fintype.card_fin _
  let A : RealizedMatrices 1 := ⟨0,fun _ _ => 1,fun _ => 1,
    (jointRealizable_rankOne_iff hc).mpr ⟨rfl,rfl⟩⟩
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨?_⟩,⟨Quotient.mk _ A⟩⟩
  intro x y
  obtain ⟨X,rfl⟩ := Quotient.exists_rep x
  obtain ⟨Y,rfl⟩ := Quotient.exists_rep y
  obtain ⟨a,b⟩ := (jointRealizable_rankOne_iff hc).mp X.realized
  obtain ⟨c,d⟩ := (jointRealizable_rankOne_iff hc).mp Y.realized
  refine Quotient.sound (show Relabels X Y from
    ⟨Equiv.refl _,Subsingleton.elim _ _,fun i j => ?_,fun i => ?_⟩)
  · change X.S i j = Y.S i j
    rw [Subsingleton.elim i X.vacuum,Subsingleton.elim j X.vacuum,a,
      Subsingleton.elim X.vacuum Y.vacuum,c]
  · change X.T i = Y.T i
    rw [Subsingleton.elim i X.vacuum,b,Subsingleton.elim X.vacuum Y.vacuum,d]

/-- Number of realizable S and inverse-twist pairs up to a common
vacuum-preserving relabeling, in ranks one through five. -/
theorem exact_counts :
    Nat.card (Classes 1) = 1 ∧ Nat.card (Classes 2) = 8 ∧
    Nat.card (Classes 3) = 24 ∧ Nat.card (Classes 4) = 55 ∧
    Nat.card (Classes 5) = 26 := by
  obtain ⟨a,b,c,d⟩ := LowRankModular.exact_counts
  exact ⟨card_rank_one,
    (ModularRankModel.card_matrixClasses.{1} (by decide : 2 ≤ 5)).trans (congrArg Prod.snd a),
    (ModularRankModel.card_matrixClasses.{1} (by decide : 3 ≤ 5)).trans (congrArg Prod.snd b),
    (ModularRankModel.card_matrixClasses.{1} (by decide : 4 ≤ 5)).trans (congrArg Prod.snd c),
    (ModularRankModel.card_matrixClasses.{1} (by decide : 5 ≤ 5)).trans (congrArg Prod.snd d)⟩

end CatLib.RealizedMatrices
