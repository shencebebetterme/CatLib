/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:13:41 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.Ordered
public import CatLib.Classification.RankFour.TwoDTwo.Spins

/-! # Ordering the corrected rotations on repeated slide eigenspaces -/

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
open TwelfthRoot

def index (z : ℂ) : Fin 3 :=
  if z = TwelfthRoot.phase (4*0) then 0 else if z = TwelfthRoot.phase (4*1) then 1 else 2

theorem index_phase (i : Fin 3) : index (TwelfthRoot.phase (4*i.val)) = i := by
  have e (j : Fin 3) : TwelfthRoot.phase (4*i.val) = TwelfthRoot.phase (4*j.val) ↔ i = j :=
    cube_injective.eq_iff
  change (if TwelfthRoot.phase (4*i.val) = TwelfthRoot.phase (4*(0 : Fin 3).val) then (0 : Fin 3)
    else if TwelfthRoot.phase (4*i.val) = TwelfthRoot.phase (4*(1 : Fin 3).val) then 1 else 2) = i
  split_ifs with a b
  · exact ((e _).mp a).symm
  · exact ((e _).mp b).symm
  have u := (e 0).not.mp a
  have v := (e 1).not.mp b
  omega

def Sorted (M : Matrices) (t : ℂ) : Prop :=
  ∀ g, M.χ (g,false) = M.χ (g,true) →
    index (M.spin t (g,false)) ≤ index (M.spin t (g,true))

def exchange (M : Matrices) (t : ℂ) (g : Bool) : Prop :=
  M.χ (g,false) = M.χ (g,true) ∧ index (M.spin t (g,true)) < index (M.spin t (g,false))

def sort (M : Matrices) (t : ℂ) : Gauge := fun g => if M.exchange t g then swap else 1

variable {M : Matrices} {t : ℂ}

theorem sorted_H (s : M.Spectral t) (g : Bool) :
    push (M.sort t) g * M.H g * pull (M.sort t) g = M.H g := by
  unfold push pull sort
  split
  · next k =>
      have x : M.H g false false = M.H g true true := k.1
      ext i j
      rw [swap_apply]
      cases i <;> cases j
      · exact x.symm
      · rw [s.diagonalH g (by decide : (!false) ≠ (!true)),s.diagonalH g (by decide : false ≠ true)]
      · rw [s.diagonalH g (by decide : (!true) ≠ (!false)),s.diagonalH g (by decide : true ≠ false)]
      exact x
  simp

theorem sorted_B (s : M.Spectral t) (g : Bool) :
    (push (M.sort t) g * M.B g * pull (M.sort t) g).IsDiag := by
  unfold push pull sort
  split
  · intro i j n
    rw [swap_apply]
    exact s.diagonalB g (by simpa)
  simpa using s.diagonalB g

theorem transfer {N : Matrices} (o : M.Oriented) (u : M.Sorted t)
    (a : N.sign = M.sign) (b : N.η = M.η) (c : ∀ g, N.H g = M.H g) (d : ∀ g, N.B g = M.B g) :
    N.Oriented ∧ N.Sorted t := by
  constructor
  · simpa only [Oriented,root,a,c] using o
  simpa only [Sorted,χ,spin,correction,Matrices.e,β,b,c,d] using u

end Matrices

open Matrices

include h in
theorem sorted :
    ∃ (S : Splitting A₀ Y₀) (M : Matrices) (t : ℂ),
      S.diagram.Realizes M ∧ M.Spectral t ∧ M.H false false false = 1 ∧ M.Oriented ∧ M.Sorted t := by
  obtain ⟨S,M,t,u,s,f,o⟩ := ordered h
  let X := M.sort t
  have one : ((1 : ℂˣ) : ℂ)^2 = 1 := by simp
  obtain ⟨N,v⟩ := (distinct h).matrices (S.changeBasis X 1) (S.change_balanced X 1 u.balanced one)
  have a (g : Bool) : N.H g = M.H g := by
    rw [S.changeH X 1 u v g one,Units.val_one,one_smul]
    exact sorted_H s g
  have b (g : Bool) : N.B g = push X g * M.B g * pull X g := by
    rw [S.changeB X 1 u v g,show Splitting.factor 1 g = 1 by simp [Splitting.factor],one_smul]
  have sg := S.change_sign X 1 u v
  have et := S.change_eta X 1 u v one
  refine ⟨_,_,t,v,change_spectral h u s X 1 v (fun g => by rw [a]; exact s.diagonalH g)
    (fun g => by rw [b]; exact sorted_B s g),by rw [a,f],?_,?_⟩
  · simpa only [Oriented,root,sg,a] using o
  have same (g i : Bool) : N.χ (g,i) = M.χ (g,i) := by simp only [χ,a]
  intro g l
  rw [same,same] at l
  by_cases d : M.exchange t g
  · have r (i : Bool) : N.spin t (g,i) = M.spin t (g,!i) := by
      have c : M.χ (g,i) = M.χ (g,!i) := by cases i; exact l; exact l.symm
      simp only [spin,correction,Matrices.e,β,et,same,c,b,X,push,pull,sort,d,ite_true,swap_apply]
    rw [r,r]
    exact d.2.le
  have r (i : Bool) : N.spin t (g,i) = M.spin t (g,i) := by
    simp [spin,correction,Matrices.e,β,et,same,b,X,push,pull,sort,d]
  rw [r,r]
  exact le_of_not_gt (fun w => d ⟨l,w⟩)

end CatLib.RankFour.TwoDTwo
