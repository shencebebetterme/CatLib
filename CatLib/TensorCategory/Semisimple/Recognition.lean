/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:47:04 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.SemisimpleLength
public import CatLib.FusionCategory.Grothendieck.FusionRules
public import CatLib.TensorCategory.Semisimple.FusionConstructors

/-! # Finite semisimple recognition of fusion categories

Compare Etingof–Nikshych–Ostrik, *On fusion categories*, §2.1, and
Etingof–Gelaki–Nikshych–Ostrik, *Tensor Categories*, §4.1. The same
rigid linear monoidal structure occurs on both sides. Finite length
and projective covers are consequences of the finite decompositions.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory

variable (k : Type*) [Field k] (C : Type*) [Category* C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- On a fixed rigid abelian category with bilinear tensor, the
multifusion axioms are precisely Hom finiteness, finite rank and
decomposition into finite sums of simples. -/
theorem isMultifusionCategory_iff_finite_semisimple :
    IsMultifusionCategory k C ↔
      (∀ X Y : C, FiniteDimensional k (X ⟶ Y)) ∧ Finite (SimpleClass C) ∧
      ∀ X : C, IsFiniteSemisimple X := by
  constructor
  · intro h
    exact ⟨h.hom_finite, h.finite_simples, h.semisimple⟩
  · rintro ⟨hom, fin, ss⟩
    let : IsMultitensorCategory k C :=
      { ‹MonoidalLinear k C› with
        hom_finite := hom
        finite_length := fun X => (ss X).hasFiniteLength }
    exact IsMultifusionCategory.ofSemisimple k C ss

omit [MonoidalLinear k C] in
/-- Over an arbitrary field, the scalar condition on the unit implies
simplicity. It means that the unit is split simple, even when other
simple objects have larger endomorphism rings. -/
theorem isFusionCategory_iff_multifusion_scalar_unit :
    IsFusionCategory k C ↔ IsMultifusionCategory k C ∧
      Function.Bijective (algebraMap k (End (𝟙_ C))) :=
  ⟨fun h => ⟨h.toIsMultifusionCategory,h.unit_scalars⟩,
    fun ⟨m,u⟩ => { m with unit_scalars := u }⟩

/-- Over an algebraically closed field the classical simple-unit
formulation agrees with the canonical scalar condition. -/
theorem isFusionCategory_iff_finite_semisimple_simple_unit [IsAlgClosed k] :
    IsFusionCategory k C ↔
      (∀ X Y : C, FiniteDimensional k (X ⟶ Y)) ∧ Finite (SimpleClass C) ∧
      (∀ X : C, IsFiniteSemisimple X) ∧ Simple (𝟙_ C) := by
  rw [isFusionCategory_iff_multifusion_scalar_unit]
  constructor
  · rintro ⟨m,u⟩
    exact ⟨m.hom_finite,m.finite_simples,m.semisimple,
      (m.semisimple _).simple_of_scalar_end k u⟩
  · rintro ⟨hom,fin,ss,s⟩
    let := (isMultifusionCategory_iff_finite_semisimple k C).mpr ⟨hom,fin,ss⟩
    exact ⟨this,split_of_isAlgClosed C k (𝟙_ C)⟩

end CatLib
