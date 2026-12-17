/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:41:25 +08:00
-/
module

public import CatLib.TensorCategory.Module.InternalHomModuleFunctor
public import CatLib.TensorCategory.Deequivariantization.CentralBaseChange

/-! # Changing the algebra of a module category

Restriction along any internal algebra morphism `u : A ⟶ D` respects
the left action of `C`. The underlying module object is unchanged and
the new action is `M.A ◁ u ≫ M.a`. For an isomorphism `e : A ≅ D`,
restriction along `e.inv` therefore gives an equivalence of module
categories `C_A ≃ C_D`. No braiding or semisimplicity is required.

See EGNO, *Tensor Categories*, §§7.2 and 7.8, for module functors and the
left action on right modules.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C]

namespace RightModules
variable {A D : C} [MonObj A] [MonObj D] (u : A ⟶ D) [IsMonHom u]

/-- Restriction of scalars commutes with left tensoring. The identity
on `X ⊗ M.A` intertwines the two right actions by naturality of `α_`. -/
def restrictScalarsLineator (X : C) (M : RightModules D) :
    X ⊙ₗ (restrictScalars u).obj M ≅ (restrictScalars u).obj (X ⊙ₗ M) :=
  Monad.Algebra.isoMk (Iso.refl (X ⊗ M.A)) (by
    change 𝟙 (X ⊗ M.A) ▷ A ≫ (X ⊗ M.A) ◁ u ≫ (α_ X M.A D).hom ≫ X ◁ M.a =
      ((α_ X M.A A).hom ≫ X ◁ (M.A ◁ u ≫ M.a)) ≫ 𝟙 _
    rw [id_whiskerRight, Category.id_comp, Category.comp_id,
      associator_naturality_right_assoc, whiskerLeft_comp])

/-- The action `M ↦ (M.A, M.A ◁ u ≫ M.a)` defines a strong module functor
from right `D`-modules to right `A`-modules. -/
def restrictScalarsModuleFunctor : ModuleFunctor C (RightModules D) (RightModules A) := by
  let F := restrictScalars u
  letI : F.LaxLeftLinear C := {
    μₗ := fun X M => (restrictScalarsLineator u X M).hom
    μₗ_naturality_left := by
      intro X Y f M
      apply Monad.Algebra.Hom.ext
      change (f ⊗ₘ 𝟙 M.A) ≫ 𝟙 _ = 𝟙 _ ≫ (f ⊗ₘ 𝟙 M.A)
      rw [Category.id_comp, Category.comp_id]
    μₗ_naturality_right := by
      intro X M N f
      apply Monad.Algebra.Hom.ext
      change (𝟙 X ⊗ₘ f.f) ≫ 𝟙 _ = 𝟙 _ ≫ (𝟙 X ⊗ₘ f.f)
      rw [Category.id_comp, Category.comp_id]
    μₗ_associativity := by
      intro X Y M
      apply Monad.Algebra.Hom.ext
      change 𝟙 _ ≫ (α_ X Y M.A).hom =
        (α_ X Y M.A).hom ≫ (𝟙 X ⊗ₘ 𝟙 (Y ⊗ M.A)) ≫ 𝟙 _
      simp
    μₗ_unitality := by
      intro M
      apply Monad.Algebra.Hom.ext
      change (λ_ M.A).hom = 𝟙 _ ≫ (λ_ M.A).hom
      rw [Category.id_comp] }
  letI (X : C) (M : RightModules D) : IsIso (Functor.LaxLeftLinear.μₗ F X M) :=
    (restrictScalarsLineator u X M).isIso_hom
  exact { toFunctor := F, linear := ModuleInternalHom.leftLinearOfIsIso (C := C) F }

end RightModules

namespace TwoCategory
variable {A D : Mon C}

/-- An algebra isomorphism `e : A ≅ D` induces a module equivalence
`C_A ≃ C_D` by restriction of scalars along `e.inv`. -/
def rightModulesEquivalence (e : A ≅ D) : ModuleEquivalence C (RightModules A.X) (RightModules D.X) where
  toModuleFunctor := RightModules.restrictScalarsModuleFunctor e.inv.hom
  isEquivalence := (RightModules.restrictIsoEquivalence e.symm).isEquivalence_functor

/-- The comparison acts as the identity on underlying objects. -/
@[simp] theorem rightModulesEquivalence_obj (e : A ≅ D) (M : RightModules A.X) :
    ((rightModulesEquivalence e).toFunctor.obj M).A = M.A := rfl

/-- The `D`-action is `M.A ◁ e.inv.hom ≫ M.a`. -/
@[simp] theorem rightModulesEquivalence_action (e : A ≅ D) (M : RightModules A.X) :
    ((rightModulesEquivalence e).toFunctor.obj M).a = M.A ◁ e.inv.hom ≫ M.a := rfl

/-- The comparison preserves the underlying map `f.f`. -/
@[simp] theorem rightModulesEquivalence_map (e : A ≅ D) {M N : RightModules A.X} (f : M ⟶ N) :
    ((rightModulesEquivalence e).toFunctor.map f).f = f.f := rfl

end TwoCategory
end CatLib
