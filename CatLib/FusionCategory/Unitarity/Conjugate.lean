/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 22:24:48 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.GaloisConjugate
public import CatLib.TensorCategory.Unitary.Basic

/-! # Complex conjugation of unitary fusion categories

Twist only the scalar action. The underlying category, monoidal
structure, adjoint and operator norms are unchanged.
-/

@[expose] public section
noncomputable section
namespace CatLib.Unitary
open CategoryTheory Category MonoidalCategory
open CStarCategory
set_option backward.isDefEq.respectTransparency false

def Conjugate (C : Type*) := C

variable {C : Type*} [Category* C]
instance : Category (Conjugate C) := inferInstanceAs (Category C)

def bar (X : C) : Conjugate C := X

def barMap {X Y : C} (f : X ⟶ Y) : bar X ⟶ bar Y := f

variable [UnitaryFusionCategory C]

instance conjugateCategory : UnitaryFusionCategory (Conjugate C) := by
  let : FusionCategory ℂ (Conjugate C) := FusionCategory.conjugate (C := C) (starRingAut (R := ℂ))
  let : CStarCategory (Conjugate C) := {
    toDaggerCategory := inferInstanceAs (DaggerCategory C)
    dagger_add := fun f g => dagger_add (C := C) f g
    dagger_smul := fun z f => dagger_smul (C := C) (star z) f
    homNorm := fun X Y => homNorm (C := C) X Y
    normCore := fun X Y => by
      let : Norm (X ⟶ Y) := homNorm (C := C) X Y
      exact {
        norm_nonneg := (normCore (C := C) X Y).norm_nonneg
        norm_smul := fun z f => by
          have e := (normCore (C := C) X Y).norm_smul (star z) f
          rw [norm_star] at e
          exact e
        norm_triangle := (normCore (C := C) X Y).norm_triangle
        norm_eq_zero_iff := (normCore (C := C) X Y).norm_eq_zero_iff }
    complete := fun X Y => complete (C := C) X Y
    norm_comp_le := fun f g => norm_comp_le (C := C) f g
    norm_comp_dagger := fun f => norm_comp_dagger (C := C) f
    comp_dagger_positive := fun f => comp_dagger_positive (C := C) f }
  let : UnitaryMonoidalCategory (Conjugate C) := inferInstanceAs (UnitaryMonoidalCategory C)
  exact UnitaryFusionCategory.ofExisting _

variable {X Y Z : C}

theorem bar_smul (z : ℂ) (f : X ⟶ Y) : barMap (z • f) = star z • barMap f := by
  change z • f = star (star z) • f
  rw [star_star]

omit [UnitaryFusionCategory C] in
theorem bar_comp (f : X ⟶ Y) (g : Y ⟶ Z) : barMap (f ≫ g) = barMap f ≫ barMap g := rfl

theorem bar_dagger (f : X ⟶ Y) : barMap (dagger f) = dagger (barMap f) := rfl

end CatLib.Unitary
