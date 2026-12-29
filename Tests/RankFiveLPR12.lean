/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:39:09 +08:00
-/
import CatLib.Classification.RankFive.LPR12

open CatLib RankFive CategoryTheory

noncomputable section

example : FusionTable.Realization.{1,0,0} ℂ (table_laws .lpr12) := LPR12.realization

example : categoryTable ℂ LPR12.labels = table .lpr12 := LPR12.categoryTable_eq

example : fusionDualClass ℂ (LPR12.labels 2) ≠ LPR12.labels 2 := by
  rw [LPR12.dual_pair.1]
  exact fun h => (by decide : (3 : Fin 5) ≠ 2) (LPR12.labels.injective h)

example : ¬ TensorCategory.IsTensorEquivalent ℂ LPR12.Category (SlTwo.SU2 4) :=
  LPR12.not_SU2

example (R : FusionTable.Realization ℂ (table_laws .lpr12)) : IsPseudoUnitary R.C :=
  LPR12.pseudoUnitary R.labels R.table_eq

example (R : FusionTable.Realization ℂ (table_laws .lpr12)) :
    fusionGlobalFPDim ℂ (C:=R.C) = 12 := by
  rw [← categoryTable_globalFPDim ℂ R.labels,R.table_eq,LPR12.global_dimension]

example (n : ℕ) (h : 0 < n) :
    categoryTable ℂ (SlTwo.SU2.Boson.modifiedLabels h) = SlTwo.modifiedTable (4*n) :=
  SlTwo.SU2.Boson.table_modified h

example (k : ℕ) (i : SlTwo.Weight k) : (SlTwo.modifiedTable k).fpDim i = SlTwo.qdim k i :=
  (SlTwo.modifiedDimensionCharacter k).fpDim_eq i

example : Nat.card (Quotient LPR12.tensorRel) = 2 := LPR12.card_tensor

example : ¬ LPR12.tensorRel.r LPR12.realization (LPR12.realization.conjugate starRingAut) :=
  LPR12.representatives.1

example {X Y : Type*} [Category* X] [FusionCategory ℂ X] [Category* Y] [FusionCategory ℂ Y]
    (e : Fin 5 ≃ SimpleClass X) (he : categoryTable ℂ e = table .lpr12)
    (f : Fin 5 ≃ SimpleClass Y) (hf : categoryTable ℂ f = table .lpr12) :
    TensorCategory.IsTensorEquivalent ℂ X Y ↔
      LPR12.binary.parameter e he = LPR12.binary.parameter f hf :=
  LPR12.binary.tensor_iff e he f hf

example (R : LPR12.TensorModel) :
    ∃ (U : Type 1) (_ : CategoryTheory.Category.{0} U) (_ : UnitaryFusionCategory U),
      TensorCategory.IsTensorEquivalent ℂ R.C U := by
  obtain ⟨U,cat,uni,l,rule,E,lin,⟨m⟩,_⟩ := LPR12.unitarizable R.labels R.table_eq
  exact ⟨U,cat,uni,(TensorCategory.isTensorEquivalent_iff ..).mpr
    ⟨E,m,E.functor.additive_of_preserves_binary_products,lin⟩⟩
