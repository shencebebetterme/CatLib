/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:53:37 +08:00
-/
module

public import CatLib.Classification.RankFour.AdjointE8.Triple
public import CatLib.FusionCategory.Grothendieck.TableSplittings
public import CatLib.Classification.RankFour.AdjointE8.Parameters

/-! # Reading the two generators and their multiplicities from the fusion table -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.AdjointE8
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096

open Limits TensorRightComparison
attribute [local instance] Abelian.hasFiniteBiproducts
variable {C : Type*} [Category* C] [FusionCategory ℂ C] {A Y : C}

open GrothendieckRing
local notation "T" => Model.adjointE8.table
variable {e : Fin 4 ≃ SimpleClass C} (h : categoryTable ℂ e = T)
include h

theorem square_label (m : A ⊗ (e 3).rep ≅ (e 2).rep) :
    Nonempty ((e 3).rep ⊗ (e 3).rep ≅ ((𝟙_ C) ⊞ (e 3).rep) ⊞ (A ⊗ (e 3).rep)) := by
  apply (of_eq_iff_iso ℂ).mp
  rw [of_biprod,of_biprod,of_iso (Model.adjointE8.table_laws.unitRepIso ℂ e h).symm,of_iso m,FusionTable.tensor_class ℂ e h, Fin.sum_univ_four]
  norm_num [Model.table,selfDualTable,Matrix.cons_val]
  abel

theorem cube_ranks (a : A ≅ (e 1).rep) (m : A ⊗ (e 3).rep ≅ (e 2).rep) :
    CubeRanks A (e 3).rep := by
  let := Fintype.ofEquiv _ e
  have d {X : C} {i : Fin 4} (u : X ≅ (e i).rep) :
      Module.finrank ℂ (X ⟶ ((e 3).rep ⊗ (e 3).rep) ⊗ (e 3).rep) =
      ∑ j : Fin 4, T 3 3 j * T j 3 i := by
    rw [(Linear.homCongr ℂ u (Iso.refl _)).finrank_eq]
    change Module.finrank ℂ (_ ⟶ (tensorRight (e 3).rep).obj _) = _
    rw [hom_finrank_map_eq_sum_simples,← e.sum_comp,← h]
    rfl
  constructor
  · rw [d (Model.adjointE8.table_laws.unitRepIso ℂ e h).symm]; decide +kernel
  · rw [d a]; decide +kernel
  · rw [d (Iso.refl (e 3).rep)]; decide +kernel
  · rw [d m]; decide +kernel

theorem trivalent_pairing : Nonempty (ExactPairing (e 3).rep (e 3).rep) :=
  ⟨Model.adjointE8.table_laws.selfPairing ℂ e h 3 rfl⟩

end CatLib.RankFour.AdjointE8
