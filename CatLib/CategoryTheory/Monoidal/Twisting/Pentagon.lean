/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 09:48:33 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Twisting.Identity

/-! # The five edges on four independent variables

Each edge is functorial in a candidate associativity isomorphism on a fixed
bifunctor. The pentagon equation here is exactly `TensorReassociation.PentagonAt`
in all final variables.
-/

@[expose] public section
noncomputable section
namespace CatLib.Twisting
open CategoryTheory Category TensorReassociation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

variable {A : TensorReassociation C}

variable (A) in
/-- Candidate associators for the given bifunctor. -/
abbrev Constraint := three A (𝟭 C) ≅ other A (𝟭 C)

/-- Split four inputs into a head and a triple. -/
def split (C : Type*) [Category* C] : ((C × C) × C) × C ⥤ C × ((C × C) × C) where
  obj X := (X.1.1.1, ((X.1.1.2, X.1.2), X.2))
  map f := (f.1.1.1, ((f.1.1.2, f.1.2), f.2))
  map_id _ := rfl
  map_comp _ _ := rfl

variable (A) in
/-- Collapse the first pair. -/
abbrev firstTwo := ((pair A).prod (𝟭 C)).prod (𝟭 C)

variable (A) in
/-- Collapse the middle pair. -/
abbrev middleTwo := (triple C C C ⋙ (𝟭 C).prod (pair A)).prod (𝟭 C)

variable (A) in
/-- Collapse the last pair. -/
abbrev lastTwo := triple (C × C) C C ⋙ (𝟭 (C × C)).prod (pair A)

variable (u : Constraint A)

/-- The edge `X ◁ α(Y,Z,W)`. -/
def edge0 : middleTwo A ⋙ other A (𝟭 C) ≅ lastTwo A ⋙ other A (𝟭 C) :=
  CategoryTheory.Functor.isoWhiskerLeft (split C)
    (CategoryTheory.Functor.isoWhiskerRight (NatIso.prod (Iso.refl (𝟭 C)) u) (pair A))

/-- The edge `α(XY,Z,W)`. -/
def edge1 : four A (𝟭 C) ≅ lastTwo A ⋙ three A (𝟭 C) :=
  CategoryTheory.Functor.isoWhiskerLeft (firstTwo A) u

/-- The edge `α(X,YZ,W)`. -/
def edge2 : middleTwo A ⋙ three A (𝟭 C) ≅ middleTwo A ⋙ other A (𝟭 C) :=
  CategoryTheory.Functor.isoWhiskerLeft (middleTwo A) u

/-- The edge `α(X,Y,ZW)`. -/
def edge3 : lastTwo A ⋙ three A (𝟭 C) ≅ lastTwo A ⋙ other A (𝟭 C) :=
  CategoryTheory.Functor.isoWhiskerLeft (lastTwo A) u

/-- The edge `α(X,Y,Z) ▷ W`. -/
def edge4 : four A (𝟭 C) ≅ middleTwo A ⋙ three A (𝟭 C) :=
  CategoryTheory.Functor.isoWhiskerRight (NatIso.prod u (Iso.refl (𝟭 C))) (pair A)

/-- The two paths around the pentagon in natural transformations. -/
def Pentagon : Prop := (edge4 u ≪≫ edge2 u) ≪≫ edge0 u = edge1 u ≪≫ edge3 u

/-- Replace the associator, leaving the bifunctor unchanged. -/
def replace : TensorReassociation C where
  tensor := A.tensor
  map := A.map
  map_id := A.map_id
  map_comp := A.map_comp
  α X Y Z := u.hom.app ((X,Y),Z)
  naturality {X X' Y Y' Z Z'} f g h :=
    u.hom.naturality (((f,g),h) : ((X,Y),Z) ⟶ ((X',Y'),Z'))

theorem pentagon_iff : Pentagon u ↔ ∀ Z, (replace u).PentagonAt Z := by
  constructor
  · intro h Z W X Y
    have he := congrArg (fun e : four A (𝟭 C) ≅ lastTwo A ⋙ other A (𝟭 C) =>
      e.hom.app (((W,X),Y),Z)) h
    change ((replace u).right ((replace u).α W X Y) Z ≫
        (replace u).α W (A.tensor X Y) Z) ≫ _ = _ at he
    rw [assoc] at he
    exact he
  · intro h
    apply Iso.ext
    refine NatTrans.ext (funext fun ⟨⟨⟨W,X⟩,Y⟩,Z⟩ => ?_)
    exact (assoc _ _ _).trans (h Z W X Y)

variable (A) in
/-- All associativity constraints satisfying the pentagon, without a chosen unit. -/
abbrev Structures := {u : Constraint A // Pentagon u}

instance coherent_replace (a : Structures A) : (replace a.val).Coherent where
  iso X Y Z := inferInstanceAs (IsIso (a.val.hom.app ((X,Y),Z)))
  pent := (pentagon_iff a.val).mp a.property

variable (A) [A.Coherent] in
/-- The basepoint, given by the original associativity constraint. -/
def original : Structures A :=
  ⟨turn A (𝟭 C), (pentagon_iff _).mpr (fun Z W X Y => Coherent.pent (A := A) Z W X Y)⟩

end CatLib.Twisting
