/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 04:17:37 +08:00
-/
module

public import CatLib.TensorCategory.Module.SeparableAlgebra
public import Mathlib.CategoryTheory.Monoidal.Opposite.Mon

/-! # Transport of separable algebras

For a strong monoidal functor the splitting of multiplication on `F(A)` is
`F(A) → F(A ⊗ A) ≅ F(A) ⊗ F(A)`. A lax functor admits the same construction
when its tensor comparison has a splitting commuting with the outer actions.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonObj
set_option backward.isDefEq.respectTransparency false

/-- A separable algebra stays separable under a lax monoidal functor when
the tensorator `q` splits by `j` and `j ∘ q` commutes with the outer actions. -/
theorem separable_of_tensorator_section {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] (F : C ⥤ D) [F.LaxMonoidal]
    (X : C) [MonObj X] [MonObj (F.obj X)]
    (j : F.obj (X ⊗ X) ⟶ F.obj X ⊗ F.obj X)
    (mul : Functor.LaxMonoidal.μ F X X ≫ F.map μ[X] = μ[F.obj X])
    (split : j ≫ Functor.LaxMonoidal.μ F X X = 𝟙 _)
    (left : μ[F.obj X] ▷ F.obj X ≫ Functor.LaxMonoidal.μ F X X ≫ j =
      (α_ _ _ _).hom ≫ F.obj X ◁ (Functor.LaxMonoidal.μ F X X ≫ j) ≫ (α_ _ _ _).inv ≫ μ[F.obj X] ▷ F.obj X)
    (right : F.obj X ◁ μ[F.obj X] ≫ Functor.LaxMonoidal.μ F X X ≫ j =
      (α_ _ _ _).inv ≫ (Functor.LaxMonoidal.μ F X X ≫ j) ▷ F.obj X ≫ (α_ _ _ _).hom ≫ F.obj X ◁ μ[F.obj X])
    (sep : IsSeparableAlgebraObject X) : IsSeparableAlgebraObject (F.obj X) := by
  open Functor.LaxMonoidal in
    let B := F.obj X
    let q := Functor.LaxMonoidal.μ F X X
    let : IsSplitEpi q := IsSplitEpi.mk' ⟨j, split⟩
    let : Epi (B ◁ q) := inferInstanceAs (Epi ((tensorLeft B).map q))
    let : Epi (q ▷ B) := inferInstanceAs (Epi ((tensorRight B).map q))
    have lm : Functor.LaxMonoidal.μ F X (X ⊗ X) ≫ F.map (α_ X X X).inv ≫ F.map (μ[X] ▷ X) ≫ j =
        B ◁ j ≫ (α_ B B B).inv ≫ μ[B] ▷ B := by
      apply (cancel_epi (B ◁ q)).mp
      dsimp only [B, q] at *
      rw [Functor.LaxMonoidal.associativity_inv_assoc, ← μ_natural_left_assoc,
        ← comp_whiskerRight_assoc, mul, left, Iso.inv_hom_id_assoc, whiskerLeft_comp, Category.assoc]
    have rm : Functor.LaxMonoidal.μ F (X ⊗ X) X ≫ F.map (α_ X X X).hom ≫ F.map (X ◁ μ[X]) ≫ j =
        j ▷ B ≫ (α_ B B B).hom ≫ B ◁ μ[B] := by
      apply (cancel_epi (q ▷ B)).mp
      dsimp only [B, q] at *
      rw [Functor.LaxMonoidal.associativity_assoc, ← μ_natural_right_assoc,
        ← whiskerLeft_comp_assoc, mul, right, Iso.hom_inv_id_assoc, comp_whiskerRight, Category.assoc]
    obtain ⟨s, hs, sec⟩ := sep
    refine ⟨F.map s ≫ j, ⟨?_, ?_⟩, ?_⟩
    · rw [← mul, Category.assoc, ← Functor.map_comp_assoc, hs.1]
      simp only [Functor.map_comp, Category.assoc, ← μ_natural_right_assoc, lm, mul, whiskerLeft_comp]
      rfl
    · rw [← mul, Category.assoc, ← Functor.map_comp_assoc, hs.2]
      simp only [Functor.map_comp, Category.assoc, ← μ_natural_left_assoc, rm, mul, comp_whiskerRight]
      rfl
    · rw [← mul, Category.assoc, ← Category.assoc j, split, Category.id_comp, ← Functor.map_comp, sec, F.map_id]

namespace IsSeparableAlgebraObject
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

/-- Strong monoidal functors carry a separability section to a separability section. -/
theorem map (F : C ⥤ D) [F.Monoidal] (A : C) [MonObj A] (h : IsSeparableAlgebraObject A) :
    letI := F.monObjObj A
    IsSeparableAlgebraObject (F.obj A) := by
  let := F.monObjObj A
  apply separable_of_tensorator_section F A (Functor.OplaxMonoidal.δ F A A) rfl (by simp) _ _ h <;> simp

/-- Reversing the tensor order transports separability, exchanging the two actions. -/
theorem mop (A : C) [MonObj A] (h : IsSeparableAlgebraObject A) :
    IsSeparableAlgebraObject (MonoidalOpposite.mop A) := by
  obtain ⟨s, hs, sec⟩ := h
  exact ⟨s.mop, ⟨congrArg Quiver.Hom.mop hs.2, congrArg Quiver.Hom.mop hs.1⟩,
    congrArg Quiver.Hom.mop sec⟩

/-- Reversing the tensor order exchanges the two bimodule equations for the section. -/
theorem unmop (A : Cᴹᵒᵖ) [MonObj A] (h : IsSeparableAlgebraObject A) :
    IsSeparableAlgebraObject A.unmop := by
  obtain ⟨s, hs, sec⟩ := h
  exact ⟨s.unmop, ⟨congrArg Quiver.Hom.unmop hs.2, congrArg Quiver.Hom.unmop hs.1⟩,
    congrArg Quiver.Hom.unmop sec⟩

end IsSeparableAlgebraObject
end CatLib
