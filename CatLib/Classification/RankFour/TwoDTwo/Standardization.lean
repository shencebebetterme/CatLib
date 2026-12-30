/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:28:51 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.StandardMatrices
public import CatLib.Classification.RankFour.TwoDTwo.DiagonalPaths
public import CatLib.Classification.RankFour.TwoDTwo.Normalized
public import CatLib.Classification.RankFour.TwoDTwo.Residual
public import CatLib.Classification.RankFour.TwoDTwo.Valid

/-! # Realizing the two residual scale choices in the original category -/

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


open Spectrum

theorem standardization {S : Splitting A₀ Y₀} {M : Matrices} (u : S.diagram.Realizes M)
    (w : standard.Matches M 1) :
    ∃ (Z : Splitting A₀ Y₀) (N : Matrices), Z.diagram.Realizes N ∧ Standardized N := by
  obtain ⟨x,p,l,r⟩ := w.residual
  have s := w.normal
  obtain ⟨N,v,n,sg,et,a,b⟩ := paired_basis h u s.toSpectral s.first (scaling x)
    (fun g => ⟨diagonalUnits_conj (x g) (s.diagonalH g),
      diagonalUnits_conj (x g) (s.diagonalB g),w.preserve x p g⟩)
  have k : standard.Matches N 1 := by
    refine ⟨n,w.line.trans sg.symm,w.skew.trans et.symm,w.transpose,?_,?_⟩
    · intro i
      rw [w.slide,Matrices.χ,Matrices.χ,a]
    intro i
    rw [w.angle]
    simp only [Matrices.spin,Matrices.correction,Matrices.e,Matrices.χ,Matrices.β,a,b,et]
  refine ⟨_,_,v,k,?_,?_⟩
  · rw [k.cell10_eq,S.changeCorner x u v,← w.cell10_eq]
    exact l
  rw [k.cell15_eq,S.changeCorner x u v,← w.cell15_eq]
  exact r

theorem standardized_of_exclusion (all : Certificate.Excluded Certificate.remaining) :
    ∃ (Z : Splitting A₀ Y₀) (N : Matrices), Z.diagram.Realizes N ∧ Standardized N := by
  obtain ⟨S,M,t,w,s,o,r⟩ := normalized h
  obtain ⟨X,u⟩ := Spectrum.exists_matches s
  have e := Certificate.unique all u (u.valid o r)
  subst X
  have f : 1 = t := by simpa [standard,minus] using u.transpose
  subst t
  exact standardization h w u

end CatLib.RankFour.TwoDTwo
