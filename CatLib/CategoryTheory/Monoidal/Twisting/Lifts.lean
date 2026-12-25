/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 09:52:47 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Twisting.Third
public import CatLib.CategoryTheory.Monoidal.Twisting.LinearKernel

/-! # Transporting associators by equivalences of the underlying tensor bifunctor

A class carries one associator to the other if it admits a monoidal lift.
This description makes independence of both the tensor comparison and the
chosen representative explicit.
-/

@[expose] public section
noncomputable section
namespace CatLib.Twisting
open CategoryTheory Category TensorReassociation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

variable {A : TensorReassociation C}

namespace Forms

/-- Take the class modulo the identity functor. -/
def of (u : Structures A) : Forms A := Quotient.mk _ u

theorem of_eq (u v : Structures A) : of u = of v ↔ Related u v := Quotient.eq

variable {u v w : Structures A} {a b : ProductAut A}

/-- Drop the associators and remember the multiplicativity of an equivalence. -/
def underlying (f : Strong (replace u.val) (replace v.val)) : Multiplicative A A :=
  ⟨f.equiv, f.forget.iso⟩

/-- A lift of an underlying class to a monoidal equivalence. -/
def Carries (a : ProductAut A) (u v : Structures A) : Prop :=
  ∃ f : Strong (replace u.val) (replace v.val), ProductAut.of (underlying f) = a

theorem carries_one : Carries 1 u v ↔ of u = of v := by
  rw [of_eq]
  constructor
  · rintro ⟨f,h⟩
    obtain ⟨e⟩ := (ProductAut.of_eq (underlying f) (.refl A)).mp h
    exact ⟨transport f.comparison e⟩
  · rintro ⟨p⟩
    exact ⟨⟨.refl,p⟩, (ProductAut.of_eq _ _).mpr ⟨Iso.refl _⟩⟩

theorem Carries.trans (h : Carries a u v) (k : Carries b v w) : Carries (b * a) u w := by
  obtain ⟨f,rfl⟩ := h
  obtain ⟨g,rfl⟩ := k
  exact ⟨f.trans g, (ProductAut.of_eq _ _).mpr ⟨Iso.refl _⟩⟩

theorem Carries.symm (h : Carries a u v) : Carries a⁻¹ v u := by
  obtain ⟨f,rfl⟩ := h
  refine ⟨f.symm, ?_⟩
  rw [← ProductAut.of_symm]
  exact (ProductAut.of_eq _ _).mpr ⟨Iso.refl _⟩

theorem Carries.unique (h : Carries a u v) (k : Carries a u w) : of v = of w :=
  carries_one.mp (by simpa using h.symm.trans k)

/-- Transport along an actual equivalence by pulling back along its inverse. -/
def push (f : Multiplicative A A) (u : Structures A) : Structures A :=
  pullStructure f.symm.iso f.symm.equiv.fullyFaithfulFunctor u

theorem carries_push (f : Multiplicative A A) (u : Structures A) :
    Carries (ProductAut.of f) u (push f u) := by
  obtain ⟨p⟩ := pullStructure_comparison f.symm.iso f.symm.equiv.fullyFaithfulFunctor u
  let g : Strong (replace (push f u).val) (replace u.val) := ⟨f.symm.equiv,p⟩
  exact ⟨g.symm, (ProductAut.of_eq _ _).mpr ⟨Iso.refl _⟩⟩

end Forms

end CatLib.Twisting
