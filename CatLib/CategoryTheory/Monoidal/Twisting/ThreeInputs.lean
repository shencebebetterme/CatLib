/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 09:38:32 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Twisting.Automorphism

/-! # All four cofaces of binary automorphisms

The two interior cofaces merge consecutive inputs via the tensorator.
Only the target associator is needed to identify the two bracketings.
-/

@[expose] public section
noncomputable section
namespace CatLib.Twisting
open CategoryTheory Category TensorReassociation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

variable {A : TensorReassociation C} {B : TensorReassociation D} {F : C ⥤ D}
  (p q : A.Comparison B F)

/-- Regroup three arguments, without any tensoring. -/
def triple (C D E : Type*) [Category* C] [Category* D] [Category* E] :
    (C × D) × E ⥤ C × D × E where
  obj X := (X.1.1, X.1.2, X.2)
  map f := (f.1.1, f.1.2, f.2)
  map_id _ := rfl
  map_comp _ _ := rfl

variable (B F) in
/-- Three outputs in the opposite bracketing. -/
abbrev other := triple C C C ⋙ F.prod (two B F) ⋙ pair B

variable (B F) [B.Coherent] in
/-- Reassociate on the outputs of `F`. -/
def turn : three B F ≅ other B F :=
  NatIso.ofComponents (fun X => asIso
    (B.α (F.obj X.1.1) (F.obj X.1.2) (F.obj X.2))) fun f =>
    B.naturality (F.map f.1.1) (F.map f.1.2) (F.map f.2)

/-- Multiply the first two outputs. -/
def headPair : three B F ≅ (pair A).prod (𝟭 C) ⋙ two B F :=
  CategoryTheory.Functor.isoWhiskerRight (NatIso.prod (constraint p) (Iso.refl F)) (pair B)

/-- Multiply the last two outputs. -/
def tailPair : other B F ≅ (triple C C C ⋙ (𝟭 C).prod (pair A)) ⋙ two B F :=
  CategoryTheory.Functor.isoWhiskerLeft (triple C C C)
    (CategoryTheory.Functor.isoWhiskerRight (NatIso.prod (Iso.refl F) (constraint p)) (pair B))

/-- First inner coface. -/
def face21 : Aut (two B F) →* Aut (three B F) :=
  pull ((pair A).prod (𝟭 C)) (headPair p)

variable (B F) in
/-- Last coface. -/
abbrev face23 := addRight B (two B F) F

variable [B.Coherent]

variable (B F) in
/-- First coface, with transport to the chosen bracketing. -/
def face20 : Aut (two B F) →* Aut (three B F) :=
  (pull (triple C C C) (turn B F)).comp (addLeft B (two B F) F)

/-- Second inner coface. -/
def face22 : Aut (two B F) →* Aut (three B F) :=
  pull (triple C C C ⋙ (𝟭 C).prod (pair A)) (turn B F ≪≫ tailPair p)

/-- The degree-two nonabelian cocycle equation of §4. -/
def TwoCycle (a : Aut (two B F)) : Prop :=
  face20 B F a * face22 p a = face23 B F a * face21 p a

variable (a : Aut (two B F)) (X Y Z : C)

theorem face20_hom :
    (face20 B F a).asIso.hom.app ((X,Y),Z) =
    B.α (F.obj X) (F.obj Y) (F.obj Z) ≫ B.left (F.obj X) (a.asIso.hom.app (Y,Z)) ≫
      inv (B.α (F.obj X) (F.obj Y) (F.obj Z)) := rfl

omit [B.Coherent] in
theorem face21_hom :
    (face21 p a).asIso.hom.app ((X,Y),Z) =
    B.right (p.μ X Y).hom (F.obj Z) ≫ a.asIso.hom.app (A.tensor X Y,Z) ≫
      B.right (p.μ X Y).inv (F.obj Z) := rfl

theorem face22_hom :
    (face22 p a).asIso.hom.app ((X,Y),Z) =
    (B.α (F.obj X) (F.obj Y) (F.obj Z) ≫ B.left (F.obj X) (p.μ Y Z).hom) ≫
      a.asIso.hom.app (X,A.tensor Y Z) ≫ (B.left (F.obj X) (p.μ Y Z).inv ≫
        inv (B.α (F.obj X) (F.obj Y) (F.obj Z))) := rfl

omit [B.Coherent] in
theorem face23_hom :
    (face23 B F a).asIso.hom.app ((X,Y),Z) =
    B.right (a.asIso.hom.app (X,Y)) (F.obj Z) := rfl

end CatLib.Twisting
