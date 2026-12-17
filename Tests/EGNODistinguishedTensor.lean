/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:16:38 +08:00
-/
import CatLib.TensorCategory.Distinguished.DoubleDual

/-! EGNO 6.4.2–3, checked with independently chosen projective covers. -/

open CategoryTheory MonoidalCategory CatLib

attribute [local instance 2000] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FiniteTensorCategory k C] {X D P : C} [Simple X] {p : P ⟶ X}

example (hD : IsDistinguishedObject D) (hp : IsProjectiveCover p) :
    ∃ q : (Pᘁ : C) ⟶ (ᘁX : C) ⊗ D, IsProjectiveCover q :=
  hD.dual_cover k hp

example (hD : IsDistinguishedObject D) (hp : IsProjectiveCover p)
    {Y : C} [Simple Y] {q : (Pᘁ : C) ⟶ Y} (hq : IsProjectiveCover q) :
    Nonempty (Y ≅ (ᘁX : C) ⊗ D) :=
  hD.dual_simple_iso k hp hq

example (hD : IsDistinguishedObject D) (hp : IsProjectiveCover p)
    {Q : C} {q : Q ⟶ (ᘁX : C)} (hq : IsProjectiveCover q) :
    Nonempty ((Pᘁ : C) ≅ Q ⊗ D) :=
  hD.dual_projective_iso k hp hq

example (hD : IsDistinguishedObject D)
    {Q R : C} {q : Q ⟶ ((Xᘁ : C)ᘁ : C)} {r : R ⟶ (ᘁ(ᘁX : C) : C)}
    (hq : IsProjectiveCover q) (hr : IsProjectiveCover r) :
    Nonempty (Q ≅ ((Dᘁ : C) ⊗ R) ⊗ D) :=
  hD.doubleDual_covers_iso k hq hr

example (hD : IsDistinguishedObject D) :
    Nonempty (((Xᘁ : C)ᘁ : C) ≅ ((Dᘁ : C) ⊗ (ᘁ(ᘁX : C) : C)) ⊗ D) :=
  hD.doubleDual_simple_iso k X

#print axioms IsProjectiveCover.map_of_equivalence
#print axioms IsDistinguishedObject.simple_dual_top
#print axioms IsDistinguishedObject.dual_cover
#print axioms IsDistinguishedObject.dual_simple_iso
#print axioms IsDistinguishedObject.dual_projective_iso
#print axioms IsProjectiveCover.doubleDual_map
#print axioms IsProjectiveCover.doubleDual_cover_iso
#print axioms IsDistinguishedObject.doubleDual_projective_iso
#print axioms IsDistinguishedObject.doubleDual_covers_iso
#print axioms IsDistinguishedObject.doubleDual_simple_iso
