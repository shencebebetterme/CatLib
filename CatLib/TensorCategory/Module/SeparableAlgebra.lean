/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 22:18:21 +08:00
-/
module

public import CatLib.CategoryTheory.SeparableMonad
public import CatLib.TensorCategory.Module.InternalRightModules
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Free retracts over a separable internal algebra

Tensoring the bimodule section of multiplication on the left gives a
separation of the right-module monad. In particular every internal right
module over a separable algebra is a retract of a free right module.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonObj
variable {C : Type*} [Category* C] [MonoidalCategory C] {A : C} [MonObj A]
set_option backward.isDefEq.respectTransparency false

/-- Separability descends along an algebra quotient split on underlying objects.
The chosen section need not be an algebra map. Right linearity of the original
comultiplication ensures its image on the quotient is independent of the lift. -/
theorem IsSeparableAlgebraObject.of_split_epi {B : C} [MonObj B] (g : A ⟶ B) [IsMonHom g]
    [IsSplitEpi g] (h : IsSeparableAlgebraObject A) : IsSeparableAlgebraObject B := by
  obtain ⟨s, hs, sec⟩ := h
  let i := section_ g
  let t := i ≫ s ≫ (g ⊗ₘ g)
  have ig : i ≫ g = 𝟙 B := IsSplitEpi.id g
  have mul : (g ⊗ₘ g) ≫ μ[B] = μ[A] ≫ g := (IsMonHom.mul_hom g).symm
  have natural : g ≫ t = s ≫ (g ⊗ₘ g) := by
    let d := g ≫ i
    have act : A ◁ d ≫ μ[A] ≫ g = μ[A] ≫ g := by
      rw [← mul, ← id_tensorHom A d, tensorHom_comp_tensorHom_assoc,
        Category.id_comp, show d ≫ g = g by simp [d, ig]]
    change g ≫ i ≫ s ≫ _ = _
    rw [← Category.assoc g i]
    apply (cancel_epi (λ_ A).hom).mp
    rw [← leftUnitor_naturality_assoc, ← MonObj.one_mul_assoc,
      ← Category.assoc μ[A] s, hs.2]
    simp only [Category.assoc]
    rw [whisker_exchange_assoc, whisker_exchange_assoc, associator_naturality_right_assoc,
      MonoidalCategory.tensorHom_def', ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc,
      Category.assoc, act, whiskerLeft_comp_assoc]
  have : IsSplitEpi (g ⊗ₘ g) :=
    IsSplitEpi.mk' ⟨i ⊗ₘ i, by rw [tensorHom_comp_tensorHom, ig, tensorHom_id, id_whiskerRight]⟩
  refine ⟨t, ⟨?_, ?_⟩, ?_⟩
  · apply (cancel_epi (g ⊗ₘ g)).mp
    rw [← Category.assoc, mul, Category.assoc, natural, ← Category.assoc, hs.1]
    rw [← id_tensorHom B t, ← tensorHom_id μ[B] B]
    rw [tensorHom_comp_tensorHom_assoc, Category.comp_id, natural]
    have fac : g ⊗ₘ (s ≫ (g ⊗ₘ g)) = (𝟙 A ⊗ₘ s) ≫ (g ⊗ₘ (g ⊗ₘ g)) := by
      simp only [tensorHom_comp_tensorHom, Category.id_comp]
    rw [fac]
    simp only [Category.assoc]
    rw [associator_inv_naturality_assoc, tensorHom_comp_tensorHom, mul]
    simp only [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id,
      Category.id_comp, id_tensorHom]
  · apply (cancel_epi (g ⊗ₘ g)).mp
    rw [← Category.assoc, mul, Category.assoc, natural, ← Category.assoc, hs.2]
    rw [← tensorHom_id t B, ← id_tensorHom B μ[B]]
    rw [tensorHom_comp_tensorHom_assoc, Category.comp_id, natural]
    have fac : (s ≫ (g ⊗ₘ g)) ⊗ₘ g = (s ⊗ₘ 𝟙 A) ≫ ((g ⊗ₘ g) ⊗ₘ g) := by
      simp only [tensorHom_comp_tensorHom, Category.id_comp]
    rw [fac]
    simp only [Category.assoc]
    rw [ associator_naturality_assoc, tensorHom_comp_tensorHom, mul]
    simp only [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
      Category.id_comp, tensorHom_id]
  · simp only [t, Category.assoc, mul]
    rw [← Category.assoc s, sec, Category.id_comp]
    exact ig

/-- An algebra isomorphism `g : A ≅ B` transports a separability section
to `(g ⊗ g) ∘ s ∘ g⁻¹`. -/
theorem IsSeparableAlgebraObject.of_iso {B : C} [MonObj B] (e : A ≅ B) [IsMonHom e.hom]
    (h : IsSeparableAlgebraObject A) : IsSeparableAlgebraObject B := by
  exact h.of_split_epi e.hom

/-- Tensor a bimodule section of the multiplication to split the monad. -/
def rightModuleSeparation (s : A ⟶ A ⊗ A) (hs : IsBimoduleComultiplication s)
    (split : s ≫ μ[A] = 𝟙 A) : MonadSeparation (rightModuleMonad A) where
  sectionMap := {
    app X := X ◁ s ≫ (α_ X A A).inv
    naturality {X Y} f := by
      change f ▷ A ≫ Y ◁ s ≫ (α_ Y A A).inv = (X ◁ s ≫ (α_ X A A).inv) ≫ (f ▷ A) ▷ A
      rw [← whisker_exchange_assoc]
      simp }
  section_mul X := by
    change (X ◁ s ≫ (α_ X A A).inv) ≫ (α_ X A A).hom ≫ X ◁ μ[A] = 𝟙 _
    simp [← whiskerLeft_comp, split]
  left_linear X := by
    change ((α_ X A A).hom ≫ X ◁ μ[A]) ≫ X ◁ s ≫ (α_ X A A).inv =
      (X ◁ s ≫ (α_ X A A).inv) ▷ A ≫ (α_ (X ⊗ A) A A).hom ≫ (X ⊗ A) ◁ μ[A]
    rw [Category.assoc, ← whiskerLeft_comp_assoc, hs.2]
    monoidal
  right_linear X := by
    change ((α_ X A A).hom ≫ X ◁ μ[A]) ≫ X ◁ s ≫ (α_ X A A).inv =
      ((X ⊗ A) ◁ s ≫ (α_ (X ⊗ A) A A).inv) ≫ ((α_ X A A).hom ≫ X ◁ μ[A]) ▷ A
    rw [Category.assoc, ← whiskerLeft_comp_assoc, hs.1]
    monoidal

/-- The free-module section commutes with left tensoring,
`i_{X⊗M} = α⁻¹ ∘ (1_X ⊗ i_M)`. -/
theorem rightModuleSeparation_tensor (s : A ⟶ A ⊗ A) (hs : IsBimoduleComultiplication s)
    (split : s ≫ μ[A] = 𝟙 A) (X : C) (M : RightModules A) :
    (rightModuleSeparation s hs split).liftMap (RightModules.tensorModule A X M) =
      X ◁ (rightModuleSeparation s hs split).liftMap M ≫ (α_ X M.A A).inv := by
  change ((ρ_ (X ⊗ M.A)).inv ≫ (X ⊗ M.A) ◁ η[A]) ≫
      ((X ⊗ M.A) ◁ s ≫ (α_ _ _ _).inv) ≫ ((α_ X M.A A).hom ≫ X ◁ M.a) ▷ A =
    X ◁ (((ρ_ M.A).inv ≫ M.A ◁ η[A]) ≫ (M.A ◁ s ≫ (α_ _ _ _).inv) ≫ M.a ▷ A) ≫ (α_ _ _ _).inv
  monoidal

namespace IsSeparableAlgebraObject

/-- Tensoring a bimodule section with the identity splits the right module monad. -/
noncomputable def separation (hA : IsSeparableAlgebraObject A) :
    MonadSeparation (rightModuleMonad A) :=
  rightModuleSeparation hA.choose hA.choose_spec.1 hA.choose_spec.2

end IsSeparableAlgebraObject

/-- The action of a module over a separable algebra has a right-linear section. -/
theorem RightModules.nonempty_freeRetract (sep : IsSeparableAlgebraObject A) (R : RightModules A) :
    Nonempty (Retract R ((rightModuleMonad A).free.obj R.A)) :=
  ⟨sep.separation.freeRetract R⟩

end CatLib
