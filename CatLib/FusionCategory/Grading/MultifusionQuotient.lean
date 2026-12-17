/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:47:16 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.GroupQuotient
public import CatLib.FusionCategory.Grading.WeakSubquotients
public import CatLib.FusionCategory.Grading.SolvableSubquotients

/-!
# Multifusion quotients

A quotient in EGNO 9.7.8 remembers the existence of a dominant tensor
functor. The target can have several summands of the unit. Choosing one
of them singles out a diagonal component to which the closure results apply.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory BlockMorita

/-- A multifusion category `D` is a quotient of a fusion category `C` if every
object of `D` is a subquotient of an image under one fixed tensor functor. -/
def IsMultifusionQuotient (k : Type*) [Field k] (C D : Type*) [Category* C]
    [Category* D] [FusionCategory k C] [MultifusionCategory k D] : Prop :=
  ∃ (F : C ⥤ D) (_ : F.Additive) (_ : F.Monoidal), IsTensorFunctor k F ∧ IsDominant F

namespace IsMultifusionQuotient

universe v
variable {k C D : Type*} [Field k] [Category.{v} C] [FusionCategory k C]
    [Category.{v} D] [MultifusionCategory k D]

theorem refl : IsMultifusionQuotient k C C :=
  ⟨𝟭 C, inferInstance, inferInstance, isTensorFunctor_of_fusion k (𝟭 C),
   fun X => ⟨X, IsSubquotientOf.refl X⟩⟩

variable [IsAlgClosed k] [CharZero k] (q : IsMultifusionQuotient k C D)
    {U : D} [Simple U] (p : Retract U (𝟙_ D))
include q

/-- EGNO 9.7.9(ii). -/
theorem groupTheoretical (h : IsGroupTheoreticalFusion k C) :
    letI := blockFusion k p
    IsGroupTheoreticalFusion k (Block p p) := by
  obtain ⟨F, _, _, _, dom⟩ := q
  exact h.quotient_diagonal p F dom

/-- EGNO 9.8.4, the quotient assertion. -/
theorem weaklyGroupTheoretical (h : IsWeaklyGroupTheoreticalFusion k C) :
    letI := blockFusion k p
    IsWeaklyGroupTheoreticalFusion k (Block p p) := by
  obtain ⟨F, _, _, _, dom⟩ := q
  exact h.quotient_diagonal p F dom

/-- EGNO 9.8.5(i), the quotient assertion. -/
theorem solvable (h : IsSolvableFusion k C) :
    letI := blockFusion k p
    IsSolvableFusion k (Block p p) := by
  obtain ⟨F, _, _, _, dom⟩ := q
  exact h.quotient_diagonal p F dom

end IsMultifusionQuotient
end CatLib
