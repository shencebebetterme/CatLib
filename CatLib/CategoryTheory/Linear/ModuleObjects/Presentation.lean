/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:30:36 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.DualFamily
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-! # A finite presentation of projective copowers
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
  {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [Linear k C] [Linear k D]

namespace DualFamily
variable (p : DualFamily k V) [HasFiniteBiproducts C]

variable (X : C) {Y : C}

/-- One copy for each generator. -/
abbrev copies := ⨁ fun _ : Fin p.n => X

def column : V →ₗ[k] (X ⟶ p.copies X) :=
  ∑ i, (p.coord i).smulRight (biproduct.ι (fun _ : Fin p.n => X) i)

variable {X} in
def row (f : V →ₗ[k] (X ⟶ Y)) : p.copies X ⟶ Y :=
  biproduct.desc fun i => f (p.vector i)

variable {X} in
@[reassoc] theorem column_row (f : V →ₗ[k] (X ⟶ Y)) (v : V) :
    p.column X v ≫ p.row f = f v := by
  simp only [column, row, LinearMap.sum_apply, LinearMap.smulRight_apply,
    Preadditive.sum_comp, Linear.smul_comp, biproduct.ι_desc]
  exact p.sum f v

/-- The projector associated to a dual family. -/
def projector : p.copies X ⟶ p.copies X := p.row (p.column X)

variable {X} in
@[reassoc] theorem projector_row (f : V →ₗ[k] (X ⟶ Y)) :
    p.projector X ≫ p.row f = p.row f := by
  apply biproduct.hom_ext'
  intro i
  rw [projector, row, biproduct.ι_desc_assoc, column_row, row, biproduct.ι_desc]

theorem idempotent : p.projector X ≫ p.projector X = p.projector X :=
  p.projector_row (p.column X)

variable [HasCokernels C]

/-- Copower by a finite projective module. -/
abbrev obj := cokernel (p.projector X - 𝟙 _)

/-- The universal family of arrows. -/
def ι : V →ₗ[k] (X ⟶ p.obj X) :=
  (Linear.rightComp k X (cokernel.π _)).comp (p.column X)

variable {X}

def desc (f : V →ₗ[k] (X ⟶ Y)) : p.obj X ⟶ Y :=
  cokernel.desc _ (p.row f) (by
    rw [Preadditive.sub_comp, p.projector_row, id_comp, sub_self])

@[reassoc] theorem ι_desc (f : V →ₗ[k] (X ⟶ Y)) (v : V) :
    p.ι X v ≫ p.desc f = f v := by
  change (p.column X v ≫ cokernel.π _) ≫ _ = _
  rw [desc, assoc, cokernel.π_desc, column_row]

theorem proj_eq :
    p.projector X ≫ cokernel.π (p.projector X - 𝟙 _) = cokernel.π _ :=
  sub_eq_zero.mp (by
    have h := cokernel.condition (p.projector X - 𝟙 _)
    rw [Preadditive.sub_comp, id_comp] at h
    exact h)

@[reassoc] theorem summand (i : Fin p.n) :
    biproduct.ι (fun _ : Fin p.n => X) i ≫ cokernel.π (p.projector X - 𝟙 _) = p.ι X (p.vector i) := by
  have h := congrArg (fun f => biproduct.ι (fun _ : Fin p.n => X) i ≫ f) (p.proj_eq (X := X))
  dsimp only [projector, row] at h
  rw [biproduct.ι_desc_assoc] at h
  exact h.symm

theorem hom_ext {f g : p.obj X ⟶ Y} (h : ∀ v, p.ι X v ≫ f = p.ι X v ≫ g) : f = g := by
  apply (cancel_epi (cokernel.π (p.projector X - 𝟙 _))).mp
  apply biproduct.hom_ext'
  intro i
  rw [p.summand_assoc, p.summand_assoc]
  exact h (p.vector i)

end DualFamily

end CatLib.ModuleObjects
