/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 05:01:47 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BraidBound
public import CatLib.FusionCategory.Deformation.AssociatorCoordinates

/-! # Columns and rows for both bracketings of three simple lines

Invalid paths give zero maps. On each valid output slot the rows are
composition-dual to the columns. These formulas hold for any vertex
bases, independently of how they were chosen.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoordinates
open CategoryTheory MonoidalCategory FusionChannels FusionMultiplicity FusionMultiplicity.Rules
open Module Matrix VertexGauge
open scoped Classical NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} {k : Type} [Field k] [IsAlgClosed k] (P : N.RigidForm k)

open FusionTree TreeFrame
attribute [local instance] RigidForm.fusion

attribute [local instance] line_simple
open Semisimple Filter

variable (b : Bases N k)

def enter (a c t : I) (i : M) : P.line t ⟶ P.line a ⊗ P.line c :=
  if h : N.allows a c t i then (vertices P b a c).col t ⟨i,h⟩ else 0

def leave (a c t : I) (i : M) : P.line a ⊗ P.line c ⟶ P.line t :=
  if h : N.allows a c t i then (vertices P b a c).row t ⟨i,h⟩ else 0

theorem enter_leave (a c t : I) (i j : M) (hj : N.allows a c t j) :
    enter P b a c t i ≫ leave P b a c t j =
      if i = j then 𝟙 (P.line t) else 0 := by
  by_cases e : i = j
  · subst i
    simp only [enter,leave,dite_eq_left hj,ite_true,TreeFrame.diag]
  · rw [ite_eq_right e,enter,leave,dite_eq_left hj]
    split
    · exact TreeFrame.off _ _ _ _ (fun h => e (congrArg Subtype.val h))
    · exact Limits.zero_comp

variable (a c d l : I)

def leftIn (x : Path I M) : P.line l ⟶ (P.line a ⊗ P.line c) ⊗ P.line d :=
  enter P b x.1 d l x.2.2 ≫ (enter P b a c x.1 x.2.1 ⊗ₘ 𝟙 (P.line d))

def leftOut (x : Path I M) : (P.line a ⊗ P.line c) ⊗ P.line d ⟶ P.line l :=
  (leave P b a c x.1 x.2.1 ⊗ₘ 𝟙 (P.line d)) ≫ leave P b x.1 d l x.2.2

def rightIn (x : Path I M) : P.line l ⟶ P.line a ⊗ P.line c ⊗ P.line d :=
  enter P b a x.1 l x.2.2 ≫ (𝟙 (P.line a) ⊗ₘ enter P b c d x.1 x.2.1)

def rightOut (x : Path I M) : P.line a ⊗ P.line c ⊗ P.line d ⟶ P.line l :=
  (𝟙 (P.line a) ⊗ₘ leave P b c d x.1 x.2.1) ≫ leave P b a x.1 l x.2.2

theorem left_orthogonal (x y : Path I M) (h : N.leftValid a c d l y) :
    leftIn P b a c d l x ≫ leftOut P b a c d l y =
      if x = y then 𝟙 (P.line l) else 0 := by
  obtain ⟨t,i,j⟩ := x
  obtain ⟨s,m,n⟩ := y
  simp only [leftValid,Bool.and_eq_true] at h
  simp only [leftIn,leftOut,Category.assoc,tensorHom_comp_tensorHom_assoc,Category.id_comp]
  by_cases e : t = s
  · subst s
    rw [enter_leave P b a c t i m h.1]
    by_cases f : i = m
    · subst m
      rw [ite_eq_left rfl,id_tensorHom_id,Category.id_comp,enter_leave P b t d l j n h.2]
      simp
    · simp [f]
  · have hz := TreeFrame.distinct k (labels P).1 e
      (enter P b a c t i ≫ leave P b a c s m)
    simp [hz,e]

theorem right_orthogonal (x y : Path I M) (h : N.rightValid a c d l y) :
    rightIn P b a c d l x ≫ rightOut P b a c d l y =
      if x = y then 𝟙 (P.line l) else 0 := by
  obtain ⟨t,i,j⟩ := x
  obtain ⟨s,m,n⟩ := y
  simp only [rightValid,Bool.and_eq_true] at h
  simp only [rightIn,rightOut,Category.assoc,tensorHom_comp_tensorHom_assoc,Category.id_comp]
  by_cases e : t = s
  · subst s
    rw [enter_leave P b c d t i m h.1]
    by_cases f : i = m
    · subst m
      rw [ite_eq_left rfl,id_tensorHom_id,Category.id_comp,enter_leave P b a t l j n h.2]
      simp
    · simp [f]
  · have hz := TreeFrame.distinct k (labels P).1 e
      (enter P b c d t i ≫ leave P b c d s m)
    simp [hz,e]

end CatLib.Frobenius.BraidCoordinates
