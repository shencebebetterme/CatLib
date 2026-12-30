/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:40:39 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.Eigenbasis

/-! # Orienting the eigenlines of the two trivalent spaces -/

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

open scoped Matrix
open Gauge
local notation "T" => Model.evenPart2D2.table

variable {e : Fin 4 ≃ SimpleClass C} (h : categoryTable ℂ e = T)
local notation "A₀" => SimpleClass.rep (e 1)
local notation "Y₀" => SimpleClass.rep (e 3)


namespace Matrices

/-- Preferred square root on the odd block. -/
def root (M : Matrices) : ℂ := if M.sign = 1 then 1 else Complex.I

/-- If the preferred square root occurs then take it first. -/
def Oriented (M : Matrices) : Prop :=
  M.H true true true = M.root → M.H true false false = M.root

def swap : Blockˣ :=
  let U : Block := fun i j => if (!i) = j then 1 else 0
  have sq : U * U = 1 := by
    ext i j
    cases i <;> cases j <;> simp [U,Matrix.mul_apply]
  ⟨U,U,sq,sq⟩

theorem swap_apply (P : Block) (i j : Bool) : (swap.val * P * (swap⁻¹).val) i j = P (!i) (!j) := by
  cases i <;> cases j <;> simp [swap,Matrix.mul_apply]

/-- Change only the order on the odd space. -/
def order (M : Matrices) : Gauge := fun g =>
  if g ∧ M.H true true true = M.root then swap else 1

theorem order_diagonal (M : Matrices) (g : Bool) {P : Block} (d : P.IsDiag) :
    (push M.order g * P * pull M.order g).IsDiag := by
  unfold push pull order
  split
  · intro i j n
    rw [swap_apply]
    exact d (by simpa)
  simpa using d

end Matrices

include h in
theorem ordered :
    ∃ (S : Splitting A₀ Y₀) (M : Matrices) (t : ℂ),
      S.diagram.Realizes M ∧ M.Spectral t ∧ M.H false false false = 1 ∧ M.Oriented := by
  obtain ⟨S,M,t,u,s⟩ := spectral h
  let c := Units.mk0 _ (s.H_ne false false)
  have hc : (c : ℂ)^2 = 1 := by
    rw [sq]
    exact s.H_square false false
  let X : Gauge := 1
  obtain ⟨N,v⟩ := (distinct h).matrices (S.changeBasis X c) (S.change_balanced X c u.balanced hc)
  have hn (g : Bool) : N.H g = (c : ℂ) • M.H g := by
    rw [S.changeH X c u v g hc]
    simp [push,pull,X]
  have b : N.Spectral t := by
    refine change_spectral h u s X c v (fun g => ?_) (fun g => ?_)
    · rw [hn]; exact (s.diagonalH g).smul _
    · rw [S.changeB X c u v]
      simp only [push,pull,X,Pi.one_apply,Units.val_one,inv_one,Matrix.one_mul,Matrix.mul_one]
      exact (s.diagonalB g).smul _
  have first : N.H false false false = 1 := by
    rw [hn,Matrix.smul_apply,smul_eq_mul]
    exact s.H_square false false
  let W := S.changeBasis X c
  have one : ((1 : ℂˣ) : ℂ)^2 = 1 := by simp
  obtain ⟨K,w⟩ := (distinct h).matrices (W.changeBasis N.order 1) (W.change_balanced N.order 1 v.balanced one)
  have eq (g : Bool) : K.H g = push N.order g * N.H g * pull N.order g := by
    rw [W.changeH N.order 1 v w g one,Units.val_one,one_smul]
  refine ⟨_,_,t,w, change_spectral h v b N.order 1 w (fun g => ?_) (fun g => ?_),?_,?_⟩
  · rw [eq]; exact N.order_diagonal g (b.diagonalH g)
  · rw [W.changeB N.order 1 v w]
    exact (N.order_diagonal g (b.diagonalB g)).smul _
  · rw [eq]
    simp [push,pull,Matrices.order,first]
  · have r : K.root = N.root := by simp [Matrices.root,W.change_sign N.order 1 v w]
    unfold Matrices.Oriented
    rw [r,eq]
    by_cases m : N.H true true true = N.root
    · simp only [push,pull,Matrices.order,m,true_and,ite_true,
        Matrices.swap_apply,Bool.not_false]
      simp
    simp [push,pull,Matrices.order,m]

end CatLib.RankFour.TwoDTwo
