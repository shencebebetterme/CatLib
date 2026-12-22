/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 02:38:05 +08:00
-/
module

public import CatLib.Models.WZW.ExceptionalThree.Table
public import CatLib.Models.WZW.Fields.Characters
public import CatLib.Modular.WZW.TypeGFusion
public import CatLib.FusionCategory.Grothendieck.TableDimension

/-! # The G₂ level-three vector rule and fusion table -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.ExceptionalThree
open CategoryTheory MonoidalCategory Limits FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1300000

abbrev Label := Weight .G₂ 3
abbrev S := W .G₂ 3
abbrev R := RibbonCategory.ribbon (C := S)

def weight : I → Label :=
  ![Weight.vacuum .G₂ 3,⟨![0,1],by decide⟩,⟨![0,2],by decide⟩,
    ⟨![0,3],by decide⟩,⟨![1,0],by decide⟩,⟨![1,1],by decide⟩]

def weights : I ≃ Label := Equiv.ofBijective weight (by
  apply (Fintype.bijective_iff_injective_and_card weight).mpr
  exact ⟨show ∀ i j, weight i = weight j → i = j by decide +kernel,by decide +kernel⟩)

def labels : I ≃ SimpleClass S := weights.trans (quantumModel .G₂ 3).labels
abbrev line (i : I) := (labels i).rep

theorem label_zero : labels 0 = fusionUnitClass ℂ := quantumModel_labels_vacuum .G₂ 3

private theorem verlinde (i j : I) :
    (categoryTable ℂ labels 1 i j : ℂ) = DynkinType.G₂.verlinde 3 (TypeG.vector (by decide)) (weight i) (weight j) :=
  (DynkinType.G₂.categorical_verlinde 3 R (quantumModel .G₂ 3).labels
    (quantumModel_labels_vacuum _ _) _
    (fun a b => congrFun (congrFun (quantumModel_normalizedS _ _) a) b)
    (TypeG.vector (by decide)) (weight i) (weight j)).symm

theorem vector_fusion (i j : I) : categoryTable ℂ labels 1 i j = table 1 i j := by
  have h : ∀ i j, table 1 i j =
      (if ∃ t : Bool × Fin 3, (weight j).degree = (weight i).degree + TypeG.step t then 1 else 0) +
        if weight j = weight i ∧ (weight i).val 1 ≠ 0 then 1 else 0 := by decide +kernel
  apply Nat.cast_injective (R:=ℂ)
  rw [verlinde,TypeG.vector_verlinde_all,h]
  simp [Nat.cast_ite]

theorem fusion : categoryTable ℂ labels = table := by
  let := Fintype.ofEquiv I labels
  have l := categoryTable_laws ℂ labels
  rw [← label_zero,Equiv.symm_apply_apply] at l
  exact unique _ l vector_fusion

theorem count (i j k : I) : Module.finrank ℂ (line k ⟶ line i ⊗ line j) = table i j k :=
  congrFun (congrFun (congrFun fusion i) j) k

theorem square (i : I) : Module.finrank ℂ (line i ⟶ line 5 ⊗ line 5) = 1 :=
  (count 5 5 i).trans ((show ∀ j, table 5 5 j = 1 by decide) i)

end CatLib.WZW.ExceptionalThree
