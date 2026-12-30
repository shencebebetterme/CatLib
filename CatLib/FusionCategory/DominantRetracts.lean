/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:41:50 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Subquotients
public import CatLib.CategoryTheory.Semisimple.Projective
public import CatLib.TensorCategory.Basic
public import Mathlib.CategoryTheory.Retract

/-! # Dominance and retracts

If all objects are projective, both legs of a subquotient split.
This applies in particular to multifusion categories.
-/

@[expose] public section
namespace CatLib

open CategoryTheory Limits

variable {A C : Type*} [Category* A] [Category* C] {X Y : C} {F : A ⥤ C}

/-- A direct summand is a subquotient. -/
theorem IsSubquotientOf.of_retract (r : Retract X Y) : IsSubquotientOf X Y :=
  ⟨X, r.i, 𝟙 X, inferInstance, inferInstance⟩

/-- In an abelian category with all objects projective, subquotients and
direct summands coincide. -/
theorem IsSubquotientOf.iff_retract [Abelian C] (p : ∀ Z : C, Projective Z) :
    IsSubquotientOf X Y ↔ Nonempty (Retract X Y) := by
  refine ⟨?_, fun ⟨r⟩ => .of_retract r⟩
  rintro ⟨Z, i, q, hi, hq⟩
  let (W : C) : Projective W := p W
  have ex := ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact i)
    hi (inferInstanceAs (Epi (cokernel.π i)))
  let s := ex.splittingOfProjective
  let r : Retract X Z := ⟨Projective.factorThru (𝟙 X) q, q, Projective.factorThru_comp ..⟩
  exact ⟨r.trans ⟨i, s.r, s.f_r⟩⟩

/-- Dominance over a semisimple abelian target is generation up to retracts. -/
theorem IsDominant.iff_retract [Abelian C] (ss : ∀ Z : C, IsFiniteSemisimple Z) :
    IsDominant F ↔ ∀ Y, ∃ X, Nonempty (Retract Y (F.obj X)) := by
  simp only [IsDominant, subquotientImage, IsSubquotientOf.iff_retract (projective_of_semisimple ss)]

variable (k : Type*) [Field k] [MultifusionCategory k C]
include k

theorem IsSubquotientOf.exists_retract (h : IsSubquotientOf X Y) : Nonempty (Retract X Y) :=
  (IsSubquotientOf.iff_retract
    (projective_of_semisimple (IsMultifusionCategory.semisimple k))).mp h

theorem IsDominant.exists_retract (dom : IsDominant F) (Y : C) :
    ∃ X, Nonempty (Retract Y (F.obj X)) :=
  (IsDominant.iff_retract (IsMultifusionCategory.semisimple k)).mp dom Y

end CatLib
