/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:05:58 +08:00
-/
module

public import CatLib.Classification.RankFive.Izumi.Embedding
public import CatLib.Classification.RankFive.Izumi.QuotientDimension
public import CatLib.Classification.RankFour.Classification
public import CatLib.FusionCategory.Grothendieck.CategoryRelabeling

/-! # The quotient is an Izumi–Xu category of multiplicity six -/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Izumi
open CategoryTheory MonoidalCategory CyclicTwo CategoricalGroupAction
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 680000

local notation "T" => table Model.izumiEquivariantization
local notation "R" => RankFour.Model.nearGroupC3Six
variable {C D : Type*} [Category* C] [FusionCategory ℂ C] [Category* D] [FusionCategory ℂ D]
    [CategoricalGroupAction Two D] [TensorGroupAction ℂ Two D]
    {e : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ e = T)
    (E : C ≌ EquivariantObject Two D) [E.functor.Monoidal] [E.functor.Additive] [E.functor.Linear ℂ]
    (ker : ∀ i : SimpleClass C, IsTensorInvertible i.rep →
        IsSumOfTensorUnits (E.functor.obj i.rep).obj)

include h E

theorem quotient_global : fusionGlobalFPDim (C := D) ℂ = 24 + 12 * Real.sqrt 3 := by
  have q := fusionGlobalFPDim_equivalence ℂ E
  rw [EquivariantObject.globalFPDim ℂ Two D,(by decide +kernel : Fintype.card Two = 2),
    fusionGlobalFPDim_numbering ℂ e] at q
  simp only [dimension h,extremal_global_dimension,Nat.cast_ofNat] at q
  linarith

include ker

theorem quotient_table :
    ∃ f : Fin 4 ≃ SimpleClass D, categoryTable ℂ f = (R).table := by
  have scale (j : SimpleClass D) :
      fusionFPDim ℂ (E.inverse.obj ((EquivariantObject.induction Two D).obj j.rep)) =
        2 * fusionFPDim ℂ j.rep := by
    rw [← fusionFPDim_map ℂ E.functor (fun a b => (Functor.Monoidal.μIso _ a b).symm)
      (Functor.Monoidal.εIso _).symm]
    refine (fusionFPDim_iso ℂ (E.counitIso.app ((EquivariantObject.induction Two D).obj j.rep))).trans ?_
    simp only [Functor.id_obj,
      EquivariantObject.fpDim_induction,(by decide +kernel : Fintype.card Two = 2),Nat.cast_ofNat]
  have total := quotient_global h E
  have rank := quotient_rank h (E.toAdjunction.comp (EquivariantObject.coinductionAdjunction Two D))
    ker scale total
  let := SimpleClass.fintype ℂ D
  have rep := (RankFour.rank_four_sharp_bounds (C := D) rank).2.2.2.mp total
  exact ((categorification_iff_relabels (C := D) ℂ (R).table_laws).mp rep).exists_categoryTable

end CatLib.RankFive.Izumi
