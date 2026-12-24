/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:10:23 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.AllowableTensor
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-! # The tensor ideal of relative projectives

FGS Proposition 3.2. The tensor ideal property only needs the
appropriate one-sided dual. Closure under both dualities follows
by retracts.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C D : Type*} [Category* C] [Category* D] {U : C ⥤ D}
  {X Y Z : C}

namespace IsProjectiveRelativeTo

section
variable {E H : Type*} [Category* E] [Category* H] {V : E ⥤ H}
  {L : C ⥤ E} {R : E ⥤ C} (a : L ⊣ R)

include a in
/-- The adjoint of a functor preserving the chosen split epimorphisms
preserves relative projectives. -/
theorem map (h : IsProjectiveRelativeTo U X)
    (hr : ∀ ⦃P Q : E⦄ (j : P ⟶ Q) [IsSplitEpi (V.map j)],
      IsSplitEpi (U.map (R.map j))) : IsProjectiveRelativeTo V (L.obj X) := by
  intro P Q j hj f
  let := hr j
  obtain ⟨g, hg⟩ := h (R.map j) (a.homEquiv X Q f)
  exact ⟨(a.homEquiv X P).symm g, by
    rw [← a.homEquiv_naturality_right_symm, hg, Equiv.symm_apply_apply]⟩

end

open MonoidalCategory
variable [MonoidalCategory C] [MonoidalCategory D] [U.Monoidal]

theorem tensorLeft [LeftRigidCategory C] (h : IsProjectiveRelativeTo U X) (Y : C) :
    IsProjectiveRelativeTo U (Y ⊗ X) :=
  h.map (tensorLeftAdjunction (ᘁY) Y)
    (fun {_ _} j _ => Allowable.split_left (ᘁY) (U := U) (f := j))

theorem tensorRight [RightRigidCategory C] (h : IsProjectiveRelativeTo U X) (Y : C) :
    IsProjectiveRelativeTo U (X ⊗ Y) :=
  h.map (tensorRightAdjunction Y Yᘁ)
    (fun {_ _} j _ => Allowable.split_right Yᘁ (U := U) (f := j))

variable [RigidCategory C]

theorem rightDual (h : IsProjectiveRelativeTo U X) : IsProjectiveRelativeTo U Xᘁ :=
  ((h.tensorLeft Xᘁ).tensorRight Xᘁ).of_retract
    { i := (ρ_ Xᘁ).inv ≫ Xᘁ ◁ η_ X Xᘁ ≫ (α_ _ _ _).inv
      r := ε_ X Xᘁ ▷ Xᘁ ≫ (λ_ Xᘁ).hom
      retract := by simp }

theorem leftDual (h : IsProjectiveRelativeTo U X) : IsProjectiveRelativeTo U (ᘁX : C) :=
  ((h.tensorRight (ᘁX)).tensorLeft (ᘁX)).of_retract
    { i := (λ_ (ᘁX)).inv ≫ η_ (ᘁX) X ▷ (ᘁX) ≫ (α_ _ _ _).hom
      r := (ᘁX) ◁ ε_ (ᘁX) X ≫ (ρ_ (ᘁX)).hom
      retract := by simp }

end IsProjectiveRelativeTo

end CatLib
