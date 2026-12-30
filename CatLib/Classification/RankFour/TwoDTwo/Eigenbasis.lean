/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:36:37 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.Diagonal
public import CatLib.Classification.RankFour.TwoDTwo.Dimension
public import CatLib.Classification.RankFour.TwoDTwo.GaugeRotation
public import CatLib.Classification.RankFour.TwoDTwo.GaugeSlide

/-! # Choosing trivalent eigenbases in an arbitrary 2D2 category -/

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


theorem spectral :
    ∃ (S : Splitting A₀ Y₀) (M : Matrices) (t : ℂ),
      S.diagram.Realizes M ∧ M.Spectral t := by
  obtain ⟨S,M,u⟩ := exists_matrices h
  choose X hD using u.laws.diagonalize (vacuum_nonzero h u).1
  have hc : ((1 : ℂˣ) : ℂ)^2 = 1 := by simp
  obtain ⟨N,v⟩ := (distinct h).matrices (S.changeBasis X 1) (S.change_balanced X 1 u.balanced hc)
  obtain ⟨nz,ne⟩ := vacuum_nonzero h v
  obtain ⟨t,ht,a,b⟩ := v.laws.transpose_signs nz ne
  refine ⟨_,_,t,v,v.laws,nz,ht,a,b,fun g => ?_, fun g => ?_⟩
  · rw [S.changeH X 1 u v g hc]
    exact (hD g).1.smul _
  · rw [S.changeB X 1 u v g]
    exact (hD g).2.smul _

theorem change_spectral {S : Splitting A₀ Y₀} {M N : Matrices} {t : ℂ} (u : S.diagram.Realizes M)
    (s : M.Spectral t) (X : Gauge) (c : ℂˣ)
    (v : (S.changeBasis X c).diagram.Realizes N)
    (dH : ∀ g, (N.H g).IsDiag) (dB : ∀ g, (N.B g).IsDiag) : N.Spectral t := by
  obtain ⟨nz,ne⟩ := vacuum_nonzero h v
  obtain ⟨a,b,k,r⟩ := v.laws.transpose_signs nz ne
  have eq : a = t := by
    apply mul_right_cancel₀ nz
    apply mul_left_cancel₀ (show (4:ℂ) ≠ 0 by norm_num)
    rw [← mul_assoc,← mul_assoc]
    apply add_left_cancel (a := N.C * N.C)
    rw [r,S.change_vacuum X c u v,s.vacuum]
  subst a
  exact ⟨v.laws,nz,b,k,r,dH,dB⟩

end CatLib.RankFour.TwoDTwo
