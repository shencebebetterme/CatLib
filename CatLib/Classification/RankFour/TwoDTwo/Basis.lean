/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:25:02 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.Extract
public import CatLib.Classification.RankFour.TwoDTwo.Balance

/-! # Changing both trivalent bases in the original category

Each multiplicity space has its own invertible two-by-two transition.
The inclusions change by the inverse matrix and the projections by the
matrix itself. The unit column is fixed.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.TwoDTwo
open CategoryTheory Category MonoidalCategory TensorRightComparison Transition
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 4096
local infixr:81 " ◁ₜ " => CategoryTheory.Functor.whiskerLeft
local infixl:81 " ▷ₜ " => CategoryTheory.Functor.whiskerRight

variable {C : Type*} [Category* C] [FusionCategory ℂ C] {A Y : C}


/-- Coordinate changes on the two multiplicity spaces. -/
abbrev Gauge := Bool → Blockˣ

namespace Gauge
variable (X : Gauge)

def push (g : Bool) : Block := ↑(X g)
def pull (g : Bool) : Block := ↑(X g)⁻¹

@[simp] theorem push_pull (g : Bool) : push X g * pull X g = 1 := Units.mul_inv _
@[simp] theorem pull_push (g : Bool) : pull X g * push X g = 1 := Units.inv_mul _

end Gauge

namespace Splitting
open Gauge
variable (S : Splitting A Y) (X : Gauge) (c : ℂˣ)
local notation "Z" => carrier A Y

private theorem delta (g i j : Bool) :
    (S.col (branch g i)).i ≫ (S.col (branch g j)).r =
      if i = j then 𝟙 (Z (g,true)) else 0 := by
  by_cases e : i = j
  · subst j
    rw [ite_eq_left rfl]
    exact (S.col _).retract
  rw [ite_eq_right e,S.orthogonal _ _ (by simpa [branch] using e)]

theorem delta_change (g i j : Bool) :
    (∑ r, pull X g r i • (S.col (branch g r)).i) ≫
      (∑ t, push X g j t • (S.col (branch g t)).r) =
        if i = j then 𝟙 (Z (g,true)) else 0 := by
  rw [Preadditive.sum_comp]
  simp only [Preadditive.comp_sum,Linear.smul_comp,Linear.comp_smul,S.delta,
    smul_ite,smul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true,smul_smul]
  rw [← Finset.sum_smul,← Matrix.mul_apply,push_pull,Matrix.one_apply]
  simp [ite_smul,eq_comm]

def channel (g i : Bool) : Retract (Z (g,true)) (Y ⊗ Y) where
  i := ∑ r, pull X g r i • (S.col (branch g r)).i
  r := ∑ r, push X g i r • (S.col (branch g r)).r
  retract := (S.delta_change X _ _ _).trans (ite_eq_left rfl)

def newCol : ∀ t : Slot, Retract (Z (out t)) (Y ⊗ Y)
  | none => S.col none
  | some (g,i) => S.channel X g i

theorem newCol_orthogonal (s t : Slot) (n : s ≠ t) :
    (S.newCol X s).i ≫ (S.newCol X t).r = 0 := by
  rcases s with _|⟨g,i⟩ <;> rcases t with _|⟨h,j⟩
  · contradiction
  · simp only [newCol,channel]
    rw [Preadditive.comp_sum]
    exact Finset.sum_eq_zero fun t _ => by
      rw [Linear.comp_smul,S.orthogonal _ _ (by simp [branch]),smul_zero]
  · simp only [newCol,channel]
    rw [Preadditive.sum_comp]
    exact Finset.sum_eq_zero fun t _ => by
      rw [Linear.smul_comp,S.orthogonal _ _ (by simp [branch]),smul_zero]
  by_cases e : g = h
  · subst h
    exact (S.delta_change X g i j).trans (ite_eq_right (by simpa using n))
  simp only [newCol,channel]
  simp only [Preadditive.sum_comp,Preadditive.comp_sum,Linear.smul_comp,Linear.comp_smul,Finset.smul_sum]
  exact Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun t _ => by
    rw [S.orthogonal _ _ (by simp [branch,e]),smul_zero,smul_zero]

theorem newCol_total : ∑ z, (S.newCol X z).r ≫ (S.newCol X z).i = 𝟙 _ := by
  rw [← S.total,Fintype.sum_option,Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  change (∑ i, (S.channel X g i).r ≫ (S.channel X g i).i) =
    ∑ i, (S.col (branch g i)).r ≫ (S.col (branch g i)).i
  simp only [channel,Preadditive.sum_comp]
  simp only [Preadditive.comp_sum,Linear.smul_comp,Linear.comp_smul,smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul,← Matrix.mul_apply,pull_push]
  simp [Matrix.one_apply,ite_smul]

def changeBasis : Splitting A Y where
  line := S.line
  pass := scaleIsoByUnit c S.pass
  col := S.newCol X
  orthogonal := S.newCol_orthogonal X
  total := S.newCol_total X

theorem change_balanced (h : S.diagram.Balanced) (v : (c : ℂ)^2 = 1) :
    (S.changeBasis X c).diagram.Balanced :=
  S.preserve_balance c h v

end Splitting
end CatLib.RankFour.TwoDTwo
