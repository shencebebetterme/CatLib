/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:41:29 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.AngleOrder
public import CatLib.Classification.RankFour.TwoDTwo.PairForm

/-! # Simultaneous normal form, including the two vacuum pairings -/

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
include h


/-- A change of trivalent bases fixing the eigencharacters and putting
the pairing in normal form. This also covers residual coordinate changes
preserving the normal form. -/
theorem paired_basis {S : Splitting A₀ Y₀} {M : Matrices} {t : ℂ} (u : S.diagram.Realizes M)
    (s : M.Spectral t) (f : M.H false false false = 1) (X : Gauge)
    (d : ∀ g, push X g * M.H g * pull X g = M.H g ∧
      push X g * M.B g * pull X g = M.B g ∧ push X g * M.P g * (push X g)ᵀ = M.form t g) :
    ∃ N : Matrices, (S.changeBasis X 1).diagram.Realizes N ∧ N.Normal t ∧
      N.sign = M.sign ∧ N.η = M.η ∧ (∀ g, N.H g = M.H g) ∧ ∀ g, N.B g = M.B g := by
  have one : ((1 : ℂˣ) : ℂ)^2 = 1 := by simp
  obtain ⟨N,v⟩ := (distinct h).matrices (S.changeBasis X 1) (S.change_balanced X 1 u.balanced one)
  have a (g : Bool) : N.H g = M.H g := by
    rw [S.changeH X 1 u v g one,Units.val_one,one_smul]
    exact (d g).1
  have b (g : Bool) : N.B g = M.B g := by
    have c : Splitting.factor 1 g = 1 := by simp [Splitting.factor]
    rw [S.changeB X 1 u v g,c,one_smul]
    exact (d g).2.1
  have sg := S.change_sign X 1 u v
  have et := S.change_eta X 1 u v one
  refine ⟨N,v,⟨change_spectral h u s X 1 v (fun g => by rw [a]; exact s.diagonalH g)
    (fun g => by rw [b]; exact s.diagonalB g),by rw [a,f], fun g => ?_⟩,sg,et,a,b⟩
  rw [S.changeP X 1 u v g,Matrices.form_congr sg et]
  exact (d g).2.2

theorem normalized :
    ∃ (S : Splitting A₀ Y₀) (M : Matrices) (t : ℂ),
      S.diagram.Realizes M ∧ M.Normal t ∧ M.Oriented ∧ M.Sorted t := by
  obtain ⟨S,M,t,u,s,f,o,r⟩ := sorted h
  choose X d using s.normal_basis
  obtain ⟨N,v,n,sg,et,a,b⟩ := paired_basis h u s f X d
  exact ⟨_,N,t,v,n,Matrices.transfer o r sg et a b⟩

end CatLib.RankFour.TwoDTwo
