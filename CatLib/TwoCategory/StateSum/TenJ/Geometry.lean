/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:13:43 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.TenJ.Double

/-! # Unlabelled incidence data and the network of a colouring

A triangle in `T (a,b,c)` has two short edges `a,b` and long edge
`c`. This keeps the sources and targets of triangle labels correct by
construction and permits distinct simplices with the same boundary.
A closed incidence array records which tetrahedra the 4-simplices use.
No topology or manifold predicate is required to contract the network.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.TenJ
open CategoryTheory Bicategory Gray
universe w v u
variable {E : Type*} {T : E × E × E → Type*} {ι σ : Type*}

/-- An ordered tetrahedron of the incidence array. -/
structure Wall (T : E × E × E → Type*) where
  e01 : E
  e12 : E
  e23 : E
  e02 : E
  e13 : E
  e03 : E
  t012 : T (e01, e12, e02)
  t013 : T (e01, e13, e03)
  t023 : T (e02, e23, e03)
  t123 : T (e12, e23, e13)

/-- A 4-simplex with all edge and triangle incidences. -/
structure Top (T : E × E × E → Type*) where
  e01 : E
  e12 : E
  e23 : E
  e34 : E
  e02 : E
  e13 : E
  e24 : E
  e03 : E
  e14 : E
  e04 : E
  t012 : T (e01, e12, e02)
  t013 : T (e01, e13, e03)
  t014 : T (e01, e14, e04)
  t023 : T (e02, e23, e03)
  t024 : T (e02, e24, e04)
  t034 : T (e03, e34, e04)
  t123 : T (e12, e23, e13)
  t124 : T (e12, e24, e14)
  t134 : T (e13, e34, e14)
  t234 : T (e23, e34, e24)

abbrev Top.f0123 (s : Top T) : Wall T :=
  ⟨s.e01,s.e12,s.e23,s.e02,s.e13,s.e03,
    s.t012,s.t013,s.t023,s.t123⟩

abbrev Top.f0134 (s : Top T) : Wall T :=
  ⟨s.e01,s.e13,s.e34,s.e03,s.e14,s.e04,
    s.t013,s.t014,s.t034,s.t134⟩

abbrev Top.f1234 (s : Top T) : Wall T :=
  ⟨s.e12,s.e23,s.e34,s.e13,s.e24,s.e14,
    s.t123,s.t124,s.t134,s.t234⟩

abbrev Top.f0124 (s : Top T) : Wall T :=
  ⟨s.e01,s.e12,s.e24,s.e02,s.e14,s.e04,
    s.t012,s.t014,s.t024,s.t124⟩

abbrev Top.f0234 (s : Top T) : Wall T :=
  ⟨s.e02,s.e23,s.e34,s.e03,s.e24,s.e04,
    s.t023,s.t024,s.t034,s.t234⟩

/-- A boundary tetrahedron and its induced orientation. -/
def Top.face (s : Top T) : Bool → Slot → Wall T × Bool
  | true => slots (s.f0123,true) (s.f0134,true) (s.f1234,true) (s.f0124,false) (s.f0234,false)
  | false => slots (s.f0234,true) (s.f0124,true) (s.f1234,false) (s.f0134,false) (s.f0123,false)

/-- A closed ordered incidence array, including the vertex count required
for normalization. Each signed tetrahedron occurs exactly once. -/
structure Geometry (T : E × E × E → Type*) (ι σ : Type*) where
  vertices : ℕ
  tetra : ι → Wall T
  simplex : σ → Top T
  pos : σ → Bool
  incidence : (Σ _ : σ, Slot) ≃ ι ⊕ ι
  matchesFace (j : Σ _ : σ, Slot) :
    Sum.elim (fun i => (tetra i,true)) (fun i => (tetra i,false)) (incidence j) =
      (simplex j.1).face (pos j.1) j.2

/-- Two oppositely oriented copies glued along their entire boundary. -/
def Top.double (s : Top T) : Geometry T Slot Bool where
  vertices := 5
  tetra := slots s.f0123 s.f0134 s.f1234 s.f0124 s.f0234
  simplex _ := s
  pos := id
  incidence := Simplex.matching
  matchesFace := by rintro ⟨b,i⟩; cases b <;> cases i <;> rfl

variable {B : Type u} [Bicategory.{w,v} B] [Strict B] (G : MonoidStructure B)
    (x : E → B) (f : ∀ a, T a → (G.obj (x a.1) (x a.2.1) ⟶ x a.2.2))

/-- Substitute object and triangle labels into a tetrahedron. -/
def Wall.label (s : Wall T) : Tetra G :=
  ⟨x s.e01,
    x s.e12,
    x s.e23,
    x s.e02,
    x s.e13,
    x s.e03,
    f _ s.t012,
    f _ s.t013,
    f _ s.t023,
    f _ s.t123⟩

/-- Substitute labels into a 4-simplex. -/
def Top.label (s : Top T) : Simplex G :=
  ⟨x s.e01,
    x s.e12,
    x s.e23,
    x s.e34,
    x s.e02,
    x s.e13,
    x s.e24,
    x s.e03,
    x s.e14,
    x s.e04,
    f _ s.t012,
    f _ s.t013,
    f _ s.t014,
    f _ s.t023,
    f _ s.t024,
    f _ s.t034,
    f _ s.t123,
    f _ s.t124,
    f _ s.t134,
    f _ s.t234⟩

/-- The boundary of the labelled 4-simplex is the labelled boundary. -/
theorem Top.label_face (s : Top T) (b : Bool) (i : Slot) :
    (s.label G x f).face b i = ⟨(s.face b i).1.label G x f,(s.face b i).2⟩ := by
  cases b <;> cases i <;> rfl

/-- Incidence and orientations are preserved by every 2-skeleton labelling. -/
def Geometry.label (K : Geometry T ι σ) : Network G ι σ where
  tetra i := (K.tetra i).label G x f
  simplex u := (K.simplex u).label G x f
  pos := K.pos
  incidence := K.incidence
  matchesFace j := by
    rw [Top.label_face, ← K.matchesFace j]
    cases K.incidence j <;> rfl

end CatLib.TwoCategory.StateSum.TenJ
