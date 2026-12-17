/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 01:12:56 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.ExtensionEquivalence

/-! # Separability of an algebra extension in local modules

If `s : B → B ⊗ B` splits the product as a bimodule map, the composite
`B → B ⊗ B → B ⊗_A B` splits the relative multiplication. This direction
works for every commutative base algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonObj Limits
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

namespace LocalModules
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  {A B : C} [MonObj A] [IsCommMonObj A] [MonObj B] [IsCommMonObj B]
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
  (u : A ⟶ B) [IsMonHom u]
local notation "L" => ofExtension u

/-- A separable commutative algebra over `A` stays separable as an algebra in
`C_A⁰`, with section `q_{B,B} ∘ s`. -/
theorem fromExtension_separable (sep : IsSeparableAlgebraObject B) :
    IsSeparableAlgebraObject (fromExtension u).X := by
  obtain ⟨s, hs, split⟩ := sep
  let q := RightModules.tensorQuotient (L).obj (L).obj
  have lin : (s ≫ q) ▷ A ≫ ((L).obj ⊗ (L).obj).a = (L).obj.a ≫ s ≫ q := by
    rw [comp_whiskerRight, Category.assoc, RightModules.tensorQuotient_action]
    change _ = (B ◁ u ≫ μ[B]) ≫ s ≫ q
    rw [Category.assoc, reassoc_of% hs.2, whisker_exchange_assoc s u, associator_naturality_right_assoc]
    change s ▷ A ≫ (α_ B B A).hom ≫ B ◁ (B ◁ u ≫ μ[B]) ≫ q = _
    rw [whiskerLeft_comp, Category.assoc]
  let t : L ⟶ L ⊗ L := (IsLocalModule A).homMk ⟨s ≫ q, lin⟩
  let F := forget A
  let := extensionAlgebra u
  let : MonObj (F.obj L) := ‹MonObj B›
  let : Epi (Functor.LaxMonoidal.μ F L L) := by rw [forget_tensorator]; infer_instance
  change IsSeparableAlgebraObject L
  refine separable_of_projected_section F L ?_ s hs split t ?_
  · rw [forget_tensorator]
    exact extensionMul_fac u
  · rw [forget_tensorator]
    rfl

end LocalModules
end CatLib
