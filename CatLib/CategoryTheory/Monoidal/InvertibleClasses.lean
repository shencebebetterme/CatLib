/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 10:18:49 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.SimpleEquivalence
public import CatLib.CategoryTheory.Monoidal.Duality.Invertible
public import Mathlib.CategoryTheory.Monoidal.Skeleton

/-! # The group of tensor-invertible isomorphism classes

The units of the monoid of isomorphism classes of C form the group of invertible
objects up to isomorphism. In a pointed category with simple unit these classes
are precisely the simple objects. See EGNO, §2.6 and §4.10.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- A two-sided tensor inverse for X is equivalent to [X] being a unit of the skeleton monoid. -/
theorem isTensorInvertible_iff_isUnit (X : C) : IsTensorInvertible X ↔ IsUnit (toSkeleton X) := by
  constructor
  · rintro ⟨Y, e, f⟩
    have hr := toSkeleton_eq_toSkeleton_iff.mpr e
    have hl := toSkeleton_eq_toSkeleton_iff.mpr f
    rw [Skeleton.toSkeleton_tensorObj] at hr hl
    exact ⟨⟨toSkeleton X, toSkeleton Y, hr, hl⟩, rfl⟩
  · rintro ⟨u, hu⟩
    refine ⟨(fromSkeleton C).obj ↑u⁻¹, toSkeleton_eq_toSkeleton_iff.mp ?_,
      toSkeleton_eq_toSkeleton_iff.mp ?_⟩ <;>
      rw [Skeleton.toSkeleton_tensorObj, toSkeleton_fromSkeleton_obj, ← hu, ← Skeleton.one_eq]
    · exact u.val_inv
    · exact u.inv_val

variable [HasZeroMorphisms C] [Simple (𝟙_ C)]

/-- Tensoring the simple unit by an invertible object X gives a simple object X ⊗ 𝟙 ≅ X. -/
theorem IsTensorInvertible.simple {X : C} (h : IsTensorInvertible X) : Simple X := by
  let := h.isEquivalence_tensorLeft
  let : Simple (X ⊗ 𝟙_ C) := simple_obj (tensorLeft X) (𝟙_ C)
  exact Simple.of_iso (ρ_ X).symm

/-- In a pointed category, i ↦ [Sᵢ] identifies the set of simples with the group
of units of the skeleton. Multiplication of units is induced by tensor product. -/
def simpleClassEquivTensorUnits (h : IsPointedTensorCategory (C := C)) : SimpleClass C ≃ (Skeleton C)ˣ := by
  let f (i : SimpleClass C) := ((isTensorInvertible_iff_isUnit i.rep).mp (h i.rep inferInstance)).unit
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro i j eq
    have eq' := congrArg Units.val eq
    change toSkeleton i.rep = toSkeleton j.rep at eq'
    simpa using SimpleClass.of_eq_iff.mpr (toSkeleton_eq_toSkeleton_iff.mp eq')
  · intro u
    let X := (fromSkeleton C).obj (u : Skeleton C)
    have hx : toSkeleton X = u := toSkeleton_fromSkeleton_obj _
    let : Simple X := ((isTensorInvertible_iff_isUnit X).mpr (hx ▸ u.isUnit)).simple
    exact ⟨.of X, Units.ext ((toSkeleton_eq_toSkeleton_iff.mpr ⟨SimpleClass.repOfIso X⟩).trans hx)⟩

/-- The underlying isomorphism class of the unit corresponding to i is [Sᵢ]. -/
@[simp] theorem simpleClassEquivTensorUnits_val (h : IsPointedTensorCategory (C := C)) (i : SimpleClass C) :
    ((simpleClassEquivTensorUnits h i : (Skeleton C)ˣ) : Skeleton C) = toSkeleton i.rep := rfl

end CatLib
