/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 12:11:46 +08:00
-/
import CatLib.FusionCategory.Center.ModuleFullCenter

/-! # The module full center and its algebra presentations -/

open CategoryTheory MonoidalCategory CatLib CatLib.ActionEnd
open CatLib.DualModuleCategory
attribute [local instance] actionLeft_preservesFiniteColimits ActionEnd.additiveRight
set_option backward.isDefEq.respectTransparency false

section
variable (k : Type*) [Field k] (C M : Type*) [Category* C] [Category* M]
    [FiniteTensorCategory k C] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M]
local notation "D" => DualModuleCategory C M k
local notation "J" => centerAction C M k ⋙ Center.forget (D)

-- Every module natural transformation from a central action to the
-- identity has a unique factorization through evaluation.
example (L : Mon (Center C)) (h : IsFullCenter k C M L) :
    ∃ p : (J).obj L.X ⟶ 𝟙_ (D), ∀ (Z : Center C) (q : (J).obj Z ⟶ 𝟙_ (D)),
      ∃! f : Z ⟶ L.X, (J).map f ≫ p = q := by
  obtain ⟨p, h, _⟩ := h
  exact ⟨p, fun Z q => (h Z).existsUnique q⟩

-- Uniqueness holds for algebra objects in the center, even without semisimplicity.
example (L R : Mon (Center C)) (h : IsFullCenter k C M L) (g : IsFullCenter k C M R) :
    Nonempty (L ≅ R) := by
  obtain ⟨i⟩ := (isFullCenter_iff k C M L).mp h
  obtain ⟨j⟩ := (isFullCenter_iff k C M R).mp g
  exact ⟨i ≪≫ j.symm⟩
end

section
universe v
variable (k : Type*) [Field k] (C M : Type*) [Category.{v} C] [Category.{v} M]
    [FusionCategory k C] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M]

-- Any algebra presentation realizes the module universal property.
example (A : Mon C) (T : ModuleEquivalence C M (RightModules A.X)) (P : FullCenter A.X) :
    IsFullCenter k C M (Mon.mk P.obj) := by
  obtain ⟨i⟩ := algebra_iso_of_presentation k C M A T P
  exact (isFullCenter_iff k C M _).mpr ⟨i.symm⟩

variable [IsAlgClosed k] [CharZero k] [Nonempty (SimpleClass M)]
    (ss : ∀ m : M, IsFiniteSemisimple m)
    (irr : IsIndecomposableSemisimpleAction (C := C) (M := M))
include ss irr

example :
    letI := FusionCategory.center k C
    ∃ L : Mon (Center C), IsFullCenter k C M L ∧ IsLagrangianAlgebra k L.X :=
  ⟨(algebra k C M).toMon, isFullCenter_algebra k C M, algebra_lagrangian k C M ss irr⟩

example (L : Mon (Center C)) (h : IsFullCenter k C M L) :
    letI := FusionCategory.center k C
    IsLagrangianAlgebra k L.X := h.lagrangian ss irr
end

#print axioms ActionEnd.isFullCenter_algebra
#print axioms ActionEnd.isFullCenter_iff
#print axioms ActionEnd.algebra_iso_of_equivalence
#print axioms ActionEnd.algebra_iso_of_presentation
#print axioms ActionEnd.algebra_lagrangian
#print axioms ActionEnd.IsFullCenter.lagrangian
