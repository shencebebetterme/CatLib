/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Bimodule.Regular
public import CatLib.TensorCategory.Module.TransportActions
public import CatLib.TensorCategory.Module.SeparableAlgebra
public import CatLib.TensorCategory.Bimodule.Free
public import CatLib.TensorCategory.Module.AlgebraObjects

@[expose] public section
/-!
# Bimodules over separable algebras are retracts of free bimodules

Let `A`, `B` be separable algebras of a monoidal category and `M` an `A`-`B`-bimodule. With
`p = η ≫ s` the image of the unit of `A` under a bimodule section `s` of its multiplication,
and `q` that of `B`, the morphism `m ↦ p' ⊗ (p'' · m · q') ⊗ q''` is a morphism of bimodules
from `M` to the free bimodule `A ⊗ (M ⊗ B)` and a section of the action map
`a ⊗ m ⊗ b ↦ a · m · b`.

* `CatLib.TensorCategory.Bimod.exists_section_actLeft`, `CatLib.TensorCategory.Bimod.exists_section_actRight`: the left
  and the right action map of a bimodule over separable algebras have linear sections.
* `CatLib.TensorCategory.Bimod.exists_retract_free`: `M` is a retract of the free bimodule on its
  underlying object.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj

namespace CatLib.TensorCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A separable algebra `A` acting on the left of a bimodule `M`: the action map
`A ⊗ M ⟶ M` has a section that commutes with the left action of `A` on the first factor and
with the right action on `M`. -/
theorem Bimod.exists_section_actLeft {A B : Mon C} (hA : IsSeparableAlgebraObject A.X)
    (M : Bimod A B) :
    ∃ i : M.X ⟶ A.X ⊗ M.X, i ≫ M.actLeft = 𝟙 M.X ∧
      M.actLeft ≫ i = A.X ◁ i ≫ (α_ A.X A.X M.X).inv ≫ μ[A.X] ▷ M.X ∧
      M.actRight ≫ i = i ▷ B.X ≫ (α_ A.X M.X B.X).hom ≫ A.X ◁ M.actRight := by
  obtain ⟨s, ⟨hl, hr⟩, hs⟩ := hA
  refine ⟨Bimod.leftSection s M.actLeft,
    Bimod.leftSection_comp s hs M.actLeft M.one_actLeft M.left_assoc,
    Bimod.comp_leftSection_eq s hl.symm hr.symm M.actLeft M.left_assoc, ?_⟩
  · unfold Bimod.leftSection
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
      associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp]
    simp only [comp_whiskerRight, Category.assoc]
    rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp,
      M.middle_assoc]
    monoidal

/-- A separable algebra `B` acting on the right of a bimodule `M`: the action map
`M ⊗ B ⟶ M` has a section that commutes with the right action of `B` on the last factor. -/
theorem Bimod.exists_section_actRight {A B : Mon C} (hB : IsSeparableAlgebraObject B.X)
    (M : Bimod A B) :
    ∃ i : M.X ⟶ M.X ⊗ B.X, i ≫ M.actRight = 𝟙 M.X ∧
      M.actRight ≫ i = i ▷ B.X ≫ (α_ M.X B.X B.X).hom ≫ M.X ◁ μ[B.X] := by
  let R := Bimodule.right M
  exact ⟨hB.separation.liftMap R, congrArg (fun f => f.f) (hB.separation.freeRetract R).retract,
    (hB.separation.lift_linear R).symm⟩

/-- **Bimodules over separable algebras are retracts of free bimodules.**  The action
map `A ⊗ (M ⊗ B) ⟶ M` of an `A`-`B`-bimodule `M` has a section that is a morphism of bimodules
when `A` and `B` are separable. -/
theorem Bimod.exists_retract_free {A B : Mon C} (hA : IsSeparableAlgebraObject A.X)
    (hB : IsSeparableAlgebraObject B.X) (M : Bimod A B) :
    ∃ (i : M ⟶ Bimod.free A B M.X) (r : Bimod.free A B M.X ⟶ M), i ≫ r = 𝟙 M := by
  obtain ⟨iL, h1, h2, h3⟩ := Bimod.exists_section_actLeft hA M
  obtain ⟨iR, k1, k2⟩ := Bimod.exists_section_actRight hB M
  refine ⟨⟨iL ≫ A.X ◁ iR, ?_, ?_⟩, Bimod.freeLift (𝟙 M.X), ?_⟩
  · change M.actLeft ≫ iL ≫ A.X ◁ iR = A.X ◁ (iL ≫ A.X ◁ iR) ≫
      (α_ A.X A.X (M.X ⊗ B.X)).inv ≫ μ[A.X] ▷ (M.X ⊗ B.X)
    rw [reassoc_of% h2, ← whisker_exchange, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      associator_inv_naturality_right_assoc]
  · change M.actRight ≫ iL ≫ A.X ◁ iR = (iL ≫ A.X ◁ iR) ▷ B.X ≫
      (α_ A.X (M.X ⊗ B.X) B.X).hom ≫ A.X ◁ ((α_ M.X B.X B.X).hom ≫ M.X ◁ μ[B.X])
    rw [reassoc_of% h3, ← MonoidalCategory.whiskerLeft_comp, k2, comp_whiskerRight,
      Category.assoc, associator_naturality_middle_assoc,
      ← MonoidalCategory.whiskerLeft_comp]
  · ext
    change (iL ≫ A.X ◁ iR) ≫ A.X ◁ (𝟙 M.X ▷ B.X ≫ M.actRight) ≫ M.actLeft = 𝟙 M.X
    rw [id_whiskerRight, Category.id_comp, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, k1, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, h1]

end CatLib.TensorCategory
