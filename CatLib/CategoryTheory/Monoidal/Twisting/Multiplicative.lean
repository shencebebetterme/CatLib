/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 09:44:36 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Twisting.SecondGroup

/-! # Autoequivalences preserving the tensor bifunctor

The comparison is an arbitrary natural isomorphism. In the group
`Aut(C,⊗)` we forget the witness and use ordinary natural isomorphism.
-/

@[expose] public section
noncomputable section
namespace CatLib.Twisting
open CategoryTheory Category TensorReassociation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

variable {A : TensorReassociation C} {B : TensorReassociation D} {P : TensorReassociation E}

/-- Preservation of the bifunctor, ignoring constraints. -/
structure Multiplicative (A : TensorReassociation C) (B : TensorReassociation D) where
  equiv : C ≌ D
  iso : two B equiv.functor ≅ pair A ⋙ equiv.functor

namespace Multiplicative

/-- Identity with identity comparison. -/
def refl (A : TensorReassociation C) : Multiplicative A A :=
  ⟨CategoryTheory.Equivalence.refl, Iso.refl _⟩

variable (f : Multiplicative A B) (g : Multiplicative B P)

/-- Composition by pasting the two comparisons. -/
def trans : Multiplicative A P where
  equiv := f.equiv.trans g.equiv
  iso := CategoryTheory.Functor.isoWhiskerLeft (f.equiv.functor.prod f.equiv.functor) g.iso ≪≫
    CategoryTheory.Functor.isoWhiskerRight f.iso g.equiv.functor

/-- Reverse the comparison using the unit and counit of an equivalence. -/
def symm : Multiplicative B A where
  equiv := f.equiv.symm
  iso :=
    CategoryTheory.Functor.isoWhiskerLeft (two A f.equiv.inverse) f.equiv.unitIso ≪≫
    CategoryTheory.Functor.isoWhiskerRight
      (CategoryTheory.Functor.isoWhiskerLeft (f.equiv.inverse.prod f.equiv.inverse) f.iso.symm ≪≫
        CategoryTheory.Functor.isoWhiskerRight
          (NatIso.prod f.equiv.counitIso f.equiv.counitIso) (pair B)) f.equiv.inverse

/-- Only the underlying equivalences are compared. -/
def Isomorphic (g : Multiplicative A B) : Prop :=
  Nonempty (f.equiv.functor ≅ g.equiv.functor)

instance setoid : Setoid (Multiplicative A B) where
  r := Isomorphic
  iseqv := {
    refl _ := ⟨Iso.refl _⟩
    symm := by rintro _ _ ⟨a⟩; exact ⟨a.symm⟩
    trans := by rintro _ _ _ ⟨a⟩ ⟨b⟩; exact ⟨a ≪≫ b⟩ }

theorem Isomorphic.comp {f f' : Multiplicative A B} {g g' : Multiplicative B P}
    (h : f.Isomorphic f') (k : g.Isomorphic g') : (f.trans g).Isomorphic (f'.trans g') := by
  obtain ⟨a⟩ := h
  obtain ⟨b⟩ := k
  exact ⟨CategoryTheory.Functor.isoWhiskerRight a g.equiv.functor ≪≫
    CategoryTheory.Functor.isoWhiskerLeft f'.equiv.functor b⟩

end Multiplicative

/-- The group `Aut(C,⊗)` of Davydov §3. -/
def ProductAut (A : TensorReassociation C) := Quotient (Multiplicative.setoid (A := A) (B := A))

namespace ProductAut

/-- Pass to classes. -/
def of (f : Multiplicative A A) : ProductAut A := Quotient.mk _ f

theorem of_eq (f g : Multiplicative A A) : of f = of g ↔ f.Isomorphic g := Quotient.eq

instance : One (ProductAut A) := ⟨of (.refl A)⟩
instance : Mul (ProductAut A) :=
  ⟨Quotient.map₂ (fun f g => g.trans f) fun _ _ h _ _ k => Multiplicative.Isomorphic.comp k h⟩
instance : Inv (ProductAut A) := ⟨fun a => of a.out.symm⟩

theorem of_mul (f g : Multiplicative A A) : of f * of g = of (g.trans f) := rfl

instance : Group (ProductAut A) := Group.ofRightAxioms
  (fun a b c => Quotient.inductionOn₃ a b c fun f g h =>
    (of_eq _ _).mpr ⟨Iso.refl _⟩)
  (fun a => Quotient.inductionOn a fun f => (of_eq _ _).mpr ⟨Iso.refl _⟩)
  (fun a => by
    let f : Multiplicative A A := Quotient.out a
    change a * of f.symm = 1
    rw [← show of f = a from Quotient.out_eq a, of_mul]
    exact (of_eq _ _).mpr ⟨f.equiv.counitIso⟩)

theorem of_symm (f : Multiplicative A A) : of f.symm = (of f)⁻¹ :=
  eq_inv_of_mul_eq_one_right ((of_eq _ _).mpr ⟨f.equiv.counitIso⟩)

end ProductAut

end CatLib.Twisting
