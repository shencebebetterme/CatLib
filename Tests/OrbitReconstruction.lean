/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:36:25 +08:00
-/
import CatLib.TensorCategory.Module.ActionEnd.OrbitReconstruction

/-! # The full center detects exact module categories across all action orbits -/

open CategoryTheory MonoidalCategory CatLib CatLib.ActionEnd

universe v
variable (k : Type*) [Field k] [IsAlgClosed k] {C M N : Type*}
    [Category.{v} C] [FiniteMultitensorCategory k C]
    [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M]
    [Category.{v} N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
    [LinearModuleCategory C N k] [FiniteAbelianCategory k N]

-- The same representing algebra suffices. Neither module needs a simple
-- object chosen in advance, and the tensor unit need not be simple.
example (ex : IsExactModuleAction C M) (ey : IsExactModuleAction C N) :
    Nonempty (ModuleEquivalence C M N) ↔
      ∃ L : Mon (Center C), IsFullCenter k C M L ∧ IsFullCenter k C N L := by
  rw [← algebra_iso_iff (k := k) ex ey]
  constructor
  · exact fun h => ⟨_, isFullCenter_algebra k C M, (isFullCenter_iff k C N _).mpr h⟩
  · rintro ⟨L,h,g⟩
    obtain ⟨i⟩ := (isFullCenter_iff k C M L).mp h
    obtain ⟨j⟩ := (isFullCenter_iff k C N L).mp g
    exact ⟨i.symm ≪≫ j⟩
