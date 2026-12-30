/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:38:26 +08:00
-/
module

public import CatLib.TensorCategory.Module.AlgebraObjects

/-! # Reflecting separability along a faithful lax monoidal functor

The tensorator need only be epic at the algebra itself. The fully faithful
strong monoidal case and the balanced quotient use the same argument.

The projected section criterion is extracted from
`CatLib.TensorCategory.Condensation.SeparableExtension` by Ce Shen.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory MonObj
set_option backward.isDefEq.respectTransparency false

/-- An epimorphic lax tensorator detects bimodule sections of multiplication.
The section upstairs projects the section downstairs along the tensorator. -/
theorem separable_of_projected_section {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] (F : C ⥤ D) [F.Faithful] [F.LaxMonoidal]
    (X : C) [MonObj X] [MonObj (F.obj X)] [Epi (Functor.LaxMonoidal.μ F X X)]
    (mul : Functor.LaxMonoidal.μ F X X ≫ F.map μ[X] = μ[F.obj X])
    (s : F.obj X ⟶ F.obj X ⊗ F.obj X) (hs : IsBimoduleComultiplication s)
    (split : s ≫ μ[F.obj X] = 𝟙 _) (t : X ⟶ X ⊗ X)
    (w : F.map t = s ≫ Functor.LaxMonoidal.μ F X X) : IsSeparableAlgebraObject X := by
  open Functor.LaxMonoidal in
    refine ⟨t, ⟨?_, ?_⟩, ?_⟩
    · apply F.map_injective
      apply (cancel_epi (Functor.LaxMonoidal.μ F X X)).mp
      simp only [Functor.map_comp]
      rw [reassoc_of% mul, ← μ_natural_right_assoc, w, whiskerLeft_comp, Category.assoc,
        associativity_inv_assoc, ← μ_natural_left, ← comp_whiskerRight_assoc, mul]
      rw [← Category.assoc, hs.1]
      simp only [Category.assoc]
    · apply F.map_injective
      apply (cancel_epi (Functor.LaxMonoidal.μ F X X)).mp
      simp only [Functor.map_comp]
      rw [reassoc_of% mul, ← μ_natural_left_assoc, w, comp_whiskerRight, Category.assoc,
        associativity_assoc, ← μ_natural_right, ← whiskerLeft_comp_assoc, mul]
      rw [← Category.assoc, hs.2]
      simp only [Category.assoc]
    · apply F.map_injective
      rw [Functor.map_comp, w, Category.assoc, mul, split, F.map_id]

end CatLib
