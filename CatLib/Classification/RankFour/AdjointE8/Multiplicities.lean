/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:53:37 +08:00
-/
module

public import CatLib.Classification.RankFour.AdjointE8.Triple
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

private theorem tensor_class (i j : Fin 4) :
    of ((e i).rep ⊗ (e j).rep) = ∑ k : Fin 4, (T i j k : ℤ) • of (e k).rep := by
  let := Fintype.ofEquiv _ e
  rw [of_eq_sum_simples ℂ,← e.sum_comp,← h]
  rfl

private theorem vacuum_label : Nonempty (𝟙_ C ≅ (e 0).rep) := by
  rw [(Model.adjointE8.table_laws.simple_labels ℂ e h).1]
  exact ⟨(fusionUnitClassRepIso ℂ).symm⟩

theorem square_label (m : A ⊗ (e 3).rep ≅ (e 2).rep) :
    Nonempty ((e 3).rep ⊗ (e 3).rep ≅ ((𝟙_ C) ⊞ (e 3).rep) ⊞ (A ⊗ (e 3).rep)) := by
  apply (of_eq_iff_iso ℂ).mp
  rw [of_biprod,of_biprod,of_iso (vacuum_label h).some,of_iso m,tensor_class h, Fin.sum_univ_four]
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
  · rw [d (vacuum_label h).some]; decide +kernel
  · rw [d a]; decide +kernel
  · rw [d (Iso.refl (e 3).rep)]; decide +kernel
  · rw [d m]; decide +kernel

theorem trivalent_pairing : Nonempty (ExactPairing (e 3).rep (e 3).rep) := by
  have d : e 3 = fusionDualClass ℂ (e 3) :=
    (Model.adjointE8.table_laws.simple_labels ℂ e h).2 3
  have iso : Nonempty ((e 3).rep ≅ ((e 3).repᘁ : C)) := by
    exact ⟨eqToIso (congrArg SimpleClass.rep d) ≪≫ fusionDualClassRepIso ℂ (e 3)⟩
  exact ⟨exactPairingCongrRight (X := (e 3).rep) iso.some⟩

end CatLib.RankFour.AdjointE8
