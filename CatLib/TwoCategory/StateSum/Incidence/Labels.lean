/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:24:40 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.TenJ.Geometry
public import CatLib.TwoCategory.StateSum.Pointed.Stokes

/-! # The 2-skeleton of an ordered chain

Extract precisely the edges and triangles occurring on a list of
ordered four-simplices. Shared subsimplices have a single label even
when they occur in many different top-dimensional cells.
-/

@[expose] public section
namespace CatLib.TwoCategory.StateSum.Incidence

variable {V : Type*} (C : Chain V)

/-- An oriented edge in the order induced by some simplex. -/
abbrev Bond := {e : V × V // ∃ c ∈ C, ∃ i j : Fin 5, i < j ∧ (c.v i,c.v j) = e}

variable {C} {c : Cell V}

def line (hc : c ∈ C) (i j : Fin 5) (h : i < j) : Bond C :=
  ⟨(c.v i,c.v j),c,hc,i,j,h,rfl⟩

/-- There is one triangle at a given triple of edges exactly when
some simplex contains that ordered face. -/
abbrev Flag (C : Chain V) (a : Bond C × Bond C × Bond C) :=
  PLift (∃ c ∈ C, ∃ i j l : Fin 5, i < j ∧ j < l ∧
    ((c.v i,c.v j),(c.v j,c.v l),(c.v i,c.v l)) = (a.1.val,a.2.1.val,a.2.2.val))

def face (hc : c ∈ C) (i j l : Fin 5) (a : i < j) (b : j < l) :
    Flag C (line hc i j a, line hc j l b, line hc i l (lt_trans a b)) :=
  ⟨c,hc,i,j,l,a,b,rfl⟩

/-- All ten edges and triangles of one 4-simplex. -/
def top (hc : c ∈ C) : TenJ.Top (Flag C) where
  e01 := line hc 0 1 (by decide)
  e12 := line hc 1 2 (by decide)
  e23 := line hc 2 3 (by decide)
  e34 := line hc 3 4 (by decide)
  e02 := line hc 0 2 (by decide)
  e13 := line hc 1 3 (by decide)
  e24 := line hc 2 4 (by decide)
  e03 := line hc 0 3 (by decide)
  e14 := line hc 1 4 (by decide)
  e04 := line hc 0 4 (by decide)
  t012 := face hc 0 1 2 (by decide) (by decide)
  t013 := face hc 0 1 3 (by decide) (by decide)
  t014 := face hc 0 1 4 (by decide) (by decide)
  t023 := face hc 0 2 3 (by decide) (by decide)
  t024 := face hc 0 2 4 (by decide) (by decide)
  t034 := face hc 0 3 4 (by decide) (by decide)
  t123 := face hc 1 2 3 (by decide) (by decide)
  t124 := face hc 1 2 4 (by decide) (by decide)
  t134 := face hc 1 3 4 (by decide) (by decide)
  t234 := face hc 2 3 4 (by decide) (by decide)

/-- Read the ordered vertex tuple from an incident tetrahedron. -/
def tuple (w : TenJ.Wall (Flag C)) : Tet V :=
  ![w.e01.val.1, w.e01.val.2, w.e12.val.2, w.e23.val.2]

def coherent (w : TenJ.Wall (Flag C)) : Prop :=
  w.e01.val.2 = w.e12.val.1 ∧ w.e12.val.2 = w.e23.val.1 ∧
  w.e02.val = (w.e01.val.1,w.e12.val.2) ∧
  w.e13.val = (w.e01.val.2,w.e23.val.2) ∧
  w.e03.val = (w.e01.val.1,w.e23.val.2)

theorem wall_ext {u w : TenJ.Wall (Flag C)} (a : coherent u) (b : coherent w)
    (h : tuple u = tuple w) : u = w := by
  have e0 : u.e01.val.1 = w.e01.val.1 := congrFun h 0
  have e1 : u.e01.val.2 = w.e01.val.2 := congrFun h 1
  have e2 : u.e12.val.2 = w.e12.val.2 := congrFun h 2
  have e3 : u.e23.val.2 = w.e23.val.2 := congrFun h 3
  have h01 : u.e01 = w.e01 := Subtype.ext (Prod.ext e0 e1)
  have h12 : u.e12 = w.e12 := Subtype.ext (Prod.ext (a.1.symm.trans (e1.trans b.1)) e2)
  have h23 : u.e23 = w.e23 :=
    Subtype.ext (Prod.ext (a.2.1.symm.trans (e2.trans b.2.1)) e3)
  have h02 : u.e02 = w.e02 := Subtype.ext (by rw [a.2.2.1,b.2.2.1,e0,e2])
  have h13 : u.e13 = w.e13 := Subtype.ext (by rw [a.2.2.2.1,b.2.2.2.1,e1,e3])
  have h03 : u.e03 = w.e03 := Subtype.ext (by rw [a.2.2.2.2,b.2.2.2.2,e0,e3])
  cases u
  cases w
  dsimp only at h01 h12 h23 h02 h13 h03
  subst_vars
  congr <;> apply Subsingleton.elim

theorem coherent_face (hc : c ∈ C) (i : TenJ.Slot) :
    coherent ((top hc).face c.pos i).1 := by
  cases c with
  | mk v b => cases b <;> cases i <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end CatLib.TwoCategory.StateSum.Incidence
