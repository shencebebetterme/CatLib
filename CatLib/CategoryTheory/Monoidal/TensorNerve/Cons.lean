/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 10:03:24 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorNerve.Cosimplicial
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Adjoining a first letter to a tensor diagram

A new interval starting at the initial vertex is the tensor product of
the new letter with the old initial interval. This includes its endpoint,
so the construction also works for the empty word.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorNerve
open CategoryTheory Category MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {I J K : Type*} [Preorder I] [Preorder J] [Preorder K]

open Diagram
variable {n : ℕ} (U : C) (X : Strings C n)

/-- The interval objects upon adding one letter. -/
def consEdge {i j : Fin (n+2)} (h : i ≤ j) : C := by
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact 𝟙_ C
  · rename_i j
    exact U ⊗ X.edge (bot_le : ⊥ ≤ j)
  · exact (not_le_of_gt (Fin.succ_pos _) h).elim
  · exact X.edge (Fin.succ_le_succ_iff.mp h)

/-- Units at both new and old vertices. -/
def consUnit (i : Fin (n+2)) : 𝟙_ C ≅ consEdge U X (le_refl i) := by
  cases i using Fin.cases
  · exact Iso.refl _
  · exact X.unit _

/-- Multiplication including the new initial vertex. -/
def consMul {i j k : Fin (n+2)} (a : i ≤ j) (b : j ≤ k) :
    consEdge U X a ⊗ consEdge U X b ≅ consEdge U X (a.trans b) := by
  cases i using Fin.cases <;> cases j using Fin.cases
  · cases k using Fin.cases <;> exact λ_ _
  · cases k using Fin.cases
    · exact (not_le_of_gt (Fin.succ_pos _) b).elim
    · rename_i j k
      exact α_ U (X.edge (bot_le : ⊥ ≤ j)) (X.edge (Fin.succ_le_succ_iff.mp b)) ≪≫
        whiskerLeftIso U (X.mul _ _)
  · exact (not_le_of_gt (Fin.succ_pos _) a).elim
  · cases k using Fin.cases
    · exact (not_le_of_gt (Fin.succ_pos _) b).elim
    · exact X.mul _ _

theorem cons_left {i j : Fin (n+2)} (a : i ≤ j) :
    (consUnit U X i).hom ▷ consEdge U X a ≫ (consMul U X (le_refl i) a).hom =
      (λ_ (consEdge U X a)).hom := by
  cases i using Fin.cases <;> cases j using Fin.cases
  · change 𝟙 _ ▷ _ ≫ _ = _
    rw [id_whiskerRight, id_comp]
    rfl
  · change 𝟙 _ ▷ _ ≫ _ = _
    rw [id_whiskerRight, id_comp]
    rfl
  · exact (not_le_of_gt (Fin.succ_pos _) a).elim
  · exact X.left _

theorem cons_right {i j : Fin (n+2)} (a : i ≤ j) :
    consEdge U X a ◁ (consUnit U X j).hom ≫ (consMul U X a (le_refl j)).hom =
      (ρ_ (consEdge U X a)).hom := by
  cases i using Fin.cases <;> cases j using Fin.cases
  · change (𝟙_ C) ◁ 𝟙 (𝟙_ C) ≫ (λ_ (𝟙_ C)).hom = (ρ_ (𝟙_ C)).hom
    monoidal
  · rename_i j
    let b : (⊥ : Fin (n+1)) ≤ j := bot_le
    change (U ⊗ X.edge b) ◁ (X.unit j).hom ≫ (α_ U (X.edge b) _).hom ≫
      U ◁ (X.mul b (le_refl j)).hom = (ρ_ (U ⊗ X.edge b)).hom
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp, X.right]
    monoidal
  · exact (not_le_of_gt (Fin.succ_pos _) a).elim
  · exact X.right _

theorem consMul_initial {i : Fin (n+2)} (a : (0 : Fin (n+2)) ≤ i) :
    (consMul U X (le_refl 0) a).hom = (λ_ (consEdge U X a)).hom := by
  have h := cons_left U X a
  change 𝟙 _ ▷ _ ≫ _ = _ at h
  rwa [id_whiskerRight, id_comp] at h

theorem cons_assoc {i j k l : Fin (n+2)} (a : i ≤ j) (b : j ≤ k) (c : k ≤ l) :
    (consMul U X a b).hom ▷ consEdge U X c ≫ (consMul U X (a.trans b) c).hom =
      (α_ (consEdge U X a) (consEdge U X b) (consEdge U X c)).hom ≫
        consEdge U X a ◁ (consMul U X b c).hom ≫ (consMul U X a (b.trans c)).hom := by
  cases i using Fin.cases <;> cases j using Fin.cases
  · rw [consMul_initial, consMul_initial]
    change (λ_ _).hom ▷ _ ≫ _ =
      (α_ (𝟙_ C) _ _).hom ≫ (𝟙_ C) ◁ _ ≫ (λ_ _).hom
    rw [leftUnitor_naturality, ← Category.assoc]
    monoidal
  · cases k using Fin.cases
    · exact (not_le_of_gt (Fin.succ_pos _) b).elim
    cases l using Fin.cases
    · exact (not_le_of_gt (Fin.succ_pos _) c).elim
    rename_i j k l
    let x := (bot_le : (⊥ : Fin (n+1)) ≤ j)
    let y := Fin.succ_le_succ_iff.mp b
    let z := Fin.succ_le_succ_iff.mp c
    change ((α_ U (X.edge x) (X.edge y)).hom ≫ U ◁ (X.mul x y).hom) ▷ X.edge z ≫
        (α_ U _ _).hom ≫ U ◁ (X.mul (x.trans y) z).hom =
      (α_ (U ⊗ X.edge x) _ _).hom ≫ (U ⊗ X.edge x) ◁ (X.mul y z).hom ≫
        (α_ U _ _).hom ≫ U ◁ (X.mul x (y.trans z)).hom
    rw [comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc,
      ← whiskerLeft_comp, X.assoc, whiskerLeft_comp, whiskerLeft_comp, associator_naturality_right_assoc]
    monoidal
  · exact (not_le_of_gt (Fin.succ_pos _) a).elim
  · cases k using Fin.cases
    · exact (not_le_of_gt (Fin.succ_pos _) b).elim
    cases l using Fin.cases
    · exact (not_le_of_gt (Fin.succ_pos _) c).elim
    exact X.assoc _ _ _

/-- Add one object on the left. -/
def cons : Strings C (n+1) where
  edge := consEdge U X
  unit := consUnit U X
  mul := consMul U X
  left := cons_left U X
  right := cons_right U X
  assoc := cons_assoc U X

end CatLib.TensorNerve
