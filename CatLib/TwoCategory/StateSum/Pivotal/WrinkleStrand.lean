/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:50:10 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.Bending

/-! # Strands with an endomorphism, up to change of strand

A decorated strand is a pair `(f, u : f ⟶ f)` modulo intertwining
isomorphisms. Pasting descends to these classes and the comparison
isomorphisms of a pseudofunctor give strict equations on classes.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory Bicategory Gray
set_option backward.isDefEq.respectTransparency false

variable {B : Type*} [Bicategory B] {X Y Z W : B}
    {C : Type*} [Bicategory C]

/-- Two coupons represent the same decorated strand when an isomorphism intertwines them. -/
def decorationSetoid (X Y : B) : Setoid (Σ f : X ⟶ Y, f ⟶ f) where
  r a b := ∃ i : a.1 ≅ b.1, a.2 ≫ i.hom = i.hom ≫ b.2
  iseqv := by
    constructor
    · exact fun a => ⟨Iso.refl _, by simp⟩
    · rintro a b ⟨i,h⟩
      refine ⟨i.symm, ?_⟩
      apply (cancel_epi i.hom).mp
      simp [← Category.assoc i.hom, ← h]
    · rintro a b c ⟨i,h⟩ ⟨j,g⟩
      refine ⟨i ≪≫ j, ?_⟩
      rw [Iso.trans_hom, ← Category.assoc, h, Category.assoc, g, Category.assoc]

/-- Isomorphism classes of endomorphisms in the hom category `X ⟶ Y`. -/
def Decorated (X Y : B) := Quotient (decorationSetoid X Y)

namespace Decorated

def mk {f : X ⟶ Y} (a : f ⟶ f) : Decorated X Y := Quotient.mk _ ⟨f,a⟩

def plain (f : X ⟶ Y) := mk (𝟙 f)

theorem eq_of_iso {f g : X ⟶ Y} {a : f ⟶ f} {b : g ⟶ g} (i : f ≅ g)
    (h : a ≫ i.hom = i.hom ≫ b) : mk a = mk b :=
  Quotient.sound (s := decorationSetoid X Y) ⟨i,h⟩

theorem plain_iso {f g : X ⟶ Y} (i : f ≅ g) : plain f = plain g :=
  eq_of_iso i (by simp)

def seq (a : Decorated X Y) (b : Decorated Y Z) : Decorated X Z :=
  Quotient.liftOn₂ a b (fun u v => mk (u.2 ▷ v.1 ≫ u.1 ◁ v.2)) (by
    rintro u v u' v' ⟨i,hi⟩ ⟨j,hj⟩
    refine Eq.trans (b := mk (u'.2 ▷ v.1 ≫ u'.1 ◁ v.2)) (eq_of_iso (whiskerRightIso i v.1) ?_)
      (eq_of_iso (whiskerLeftIso u'.1 j) ?_)
    · change (u.2 ▷ v.1 ≫ u.1 ◁ v.2) ≫ i.hom ▷ v.1 =
        i.hom ▷ v.1 ≫ u'.2 ▷ v.1 ≫ u'.1 ◁ v.2
      rw [Category.assoc, whisker_exchange, ← Category.assoc, ← comp_whiskerRight,
        hi, comp_whiskerRight, Category.assoc]
    · change (u'.2 ▷ v.1 ≫ u'.1 ◁ v.2) ≫ u'.1 ◁ j.hom =
        u'.1 ◁ j.hom ≫ u'.2 ▷ v'.1 ≫ u'.1 ◁ v'.2
      rw [Category.assoc, ← whiskerLeft_comp, hj, whiskerLeft_comp,
        ← Category.assoc, ← whisker_exchange, Category.assoc])

scoped infixr:81 " ⋆ᵈ " => Decorated.seq

theorem seq_plain (f : X ⟶ Y) (g : Y ⟶ Z) :
    plain f ⋆ᵈ plain g = plain (f ≫ g) := by
  change mk (𝟙 f ▷ g ≫ f ◁ 𝟙 g) = _
  simp [plain]

theorem seq_mk {f : X ⟶ Y} {g : Y ⟶ Z} (u : f ⟶ f) (v : g ⟶ g) :
    mk u ⋆ᵈ mk v = mk (u ▷ g ≫ f ◁ v) := rfl

theorem assoc (a : Decorated X Y) (b : Decorated Y Z) (c : Decorated Z W) :
    (a ⋆ᵈ b) ⋆ᵈ c = a ⋆ᵈ b ⋆ᵈ c := by
  refine Quotient.inductionOn a ?_
  rintro ⟨f,u⟩
  refine Quotient.inductionOn b ?_
  rintro ⟨g,v⟩
  refine Quotient.inductionOn c ?_
  rintro ⟨h,w⟩
  apply eq_of_iso (α_ f g h)
  simp only [comp_whiskerRight,whiskerLeft_comp,Category.assoc,
    associator_naturality_right,associator_naturality_middle_assoc,associator_naturality_left_assoc]

@[simp] theorem left_id (a : Decorated X Y) : plain (𝟙 X) ⋆ᵈ a = a := by
  refine Quotient.inductionOn a ?_
  rintro ⟨f,u⟩
  apply eq_of_iso (λ_ f)
  simp

@[simp] theorem right_id (a : Decorated X Y) : a ⋆ᵈ plain (𝟙 Y) = a := by
  refine Quotient.inductionOn a ?_
  rintro ⟨f,u⟩
  apply eq_of_iso (ρ_ f)
  simp

def push (F : B ⥤ᵖ C) (a : Decorated X Y) : Decorated (F.obj X) (F.obj Y) :=
  Quotient.liftOn a (fun u => mk (F.map₂ u.2)) (by
    rintro u v ⟨i,h⟩
    apply eq_of_iso (F.map₂Iso i)
    change F.map₂ _ ≫ F.map₂ _ = F.map₂ _ ≫ F.map₂ _
    rw [← F.map₂_comp, h, F.map₂_comp])

theorem push_mk (F : B ⥤ᵖ C) {f : X ⟶ Y} (a : f ⟶ f) :
    push F (mk a) = mk (F.map₂ a) := rfl

theorem push_seq (F : B ⥤ᵖ C) (a : Decorated X Y) (b : Decorated Y Z) :
    push F (a ⋆ᵈ b) = push F a ⋆ᵈ push F b := by
  refine Quotient.inductionOn a ?_
  rintro ⟨f,u⟩
  refine Quotient.inductionOn b ?_
  rintro ⟨g,v⟩
  apply eq_of_iso (F.mapComp f g)
  rw [F.map₂_comp,F.map₂_whisker_right,F.map₂_whisker_left]
  simp

open scoped CategoryTheory.Prod

def pair {U V : C} (a : Decorated X Y) (b : Decorated U V) : Decorated (X,U) (Y,V) :=
  Quotient.liftOn₂ a b
    (fun u v => mk (X := (X,U)) (Y := (Y,V)) (f := (u.1,v.1)) (u.2 ×ₘ v.2)) (by
      rintro u v u' v' ⟨i,hi⟩ ⟨j,hj⟩
      exact eq_of_iso { hom := i.hom ×ₘ j.hom, inv := i.inv ×ₘ j.inv } (Prod.ext hi hj))

theorem pair_seq {A U V : C} (a : Decorated X Y) (b : Decorated Y Z)
    (c : Decorated A U) (d : Decorated U V) :
    pair a c ⋆ᵈ pair b d = pair (a ⋆ᵈ b) (c ⋆ᵈ d) := by
  refine Quotient.inductionOn a fun _ => Quotient.inductionOn b fun _ =>
    Quotient.inductionOn c fun _ => Quotient.inductionOn d fun _ => rfl

theorem transport {F H : B ⥤ᵖ C} (p : F = H) (a : Decorated X Y) :
    push F a ⋆ᵈ plain (eqToHom (congrArg (fun L : B ⥤ᵖ C => L.obj Y) p)) =
    plain (eqToHom (congrArg (fun L : B ⥤ᵖ C => L.obj X) p)) ⋆ᵈ push H a := by
  subst H
  rw [eqToHom_refl,eqToHom_refl,left_id,right_id]

variable [Strict B] (G : MonoidStructure B)
def tensor (a : Decorated X Y) (b : Decorated Z W) : Decorated (G.obj X Z) (G.obj Y W) :=
  push G.tensor (pair a b)

def left (X : B) (b : Decorated Z W) := tensor G (plain (𝟙 X)) b
def right (a : Decorated X Y) (Z : B) := tensor G a (plain (𝟙 Z))

theorem left_eq (X : B) (b : Decorated Z W) :
    left G X b = push (leftTensor G X) b := Quotient.inductionOn b fun _ => rfl

theorem right_eq (a : Decorated X Y) (Z : B) :
    right G a Z = push (rightTensor G Z) a := Quotient.inductionOn a fun _ => rfl

theorem left_seq (X : B) (b : Decorated Y Z) (c : Decorated Z W) :
    left G X (b ⋆ᵈ c) = left G X b ⋆ᵈ left G X c := by simp only [left_eq,push_seq]

theorem right_seq (a : Decorated X Y) (b : Decorated Y Z) (W : B) :
    right G (a ⋆ᵈ b) W = right G a W ⋆ᵈ right G b W := by simp only [right_eq,push_seq]

theorem left_plain (X : B) (f : Y ⟶ Z) : left G X (plain f) = plain (G.L X f) := by
  rw [left_eq,plain,push_mk,PrelaxFunctor.map₂_id]; rfl

theorem right_plain (f : Y ⟶ Z) (X : B) : right G (plain f) X = plain (G.R f X) := by
  rw [right_eq,plain,push_mk,PrelaxFunctor.map₂_id]; rfl

theorem ll (X Y : B) (c : Decorated Z W) :
    left G (G.obj X Y) c ⋆ᵈ plain (G.α X Y W) =
      plain (G.α X Y Z) ⋆ᵈ left G X (left G Y c) := by
  have e : tensor G (plain (𝟙 X)) (plain (𝟙 Y)) = plain (𝟙 (G.obj X Y)) := by
    change left G X (plain (𝟙 Y)) = _
    rw [left_plain]; exact congrArg plain (G.map_id_id X Y)
  unfold left
  rw [← e]
  exact Quotient.inductionOn c (fun a => transport G.assoc (X := ((X,Y),Z)) (Y := ((X,Y),W))
    (pair (pair (plain (𝟙 X)) (plain (𝟙 Y))) (Quotient.mk _ a)))

theorem exchange (a : Decorated X Y) (b : Decorated Z W) :
    right G a Z ⋆ᵈ left G Y b = left G X b ⋆ᵈ right G a W := by
  unfold left right tensor
  rw [← push_seq,← push_seq,pair_seq,pair_seq,left_id,right_id,left_id,right_id]

theorem left_inv (t : Decorated X Y) :
    plain (eqToHom (G.left_obj X).symm) ⋆ᵈ left G G.unit t =
      t ⋆ᵈ plain (eqToHom (G.left_obj Y).symm) := by
  have e : left G G.unit t ⋆ᵈ plain (eqToHom (G.left_obj Y)) =
      plain (eqToHom (G.left_obj X)) ⋆ᵈ t := by
    rw [left_eq]
    exact Quotient.inductionOn t (fun a => transport G.left (Quotient.mk _ a))
  have w := congrArg (fun v => plain (eqToHom (G.left_obj X).symm) ⋆ᵈ v ⋆ᵈ
    plain (eqToHom (G.left_obj Y).symm)) e
  rw [assoc, seq_plain, eqToHom_trans, eqToHom_refl, right_id,
    assoc (plain (eqToHom (G.left_obj X))) t, ← assoc, seq_plain, eqToHom_trans,
    eqToHom_refl, left_id] at w
  exact w

end Decorated
end CatLib.TwoCategory.StateSum
