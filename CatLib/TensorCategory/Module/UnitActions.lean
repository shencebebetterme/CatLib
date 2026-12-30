/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:58:29 +08:00
-/
module

public import CatLib.TensorCategory.Module.InternalRightModules
public import CatLib.TensorCategory.Module.ModuleEquivalence

/-! # Modules over the tensor unit

The unit law forces the right action, and forgetting it is a module
equivalence. Extracted from the proof of the matrix algebra converse
by Ce Shen.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleInternalHom
open CategoryTheory MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C]

variable (C)
local notation "U" => Monad.forget (rightModuleMonad (Mon.X (Mon.trivial C)))

/-- Forgetting a unit action commutes with tensoring on the left. -/
@[instance_reducible] def forgetUnitLinear : (U).LeftLinear C := by
  letI : (U).LaxLeftLinear C := {
    μₗ := fun Z M => 𝟙 (Z ⊗ M.A)
    μₗ_naturality_left := by
      intro X Y f M
      change f ▷ M.A ≫ 𝟙 _ = 𝟙 _ ≫ (f ⊗ₘ 𝟙 M.A)
      simp
    μₗ_naturality_right := by
      intro X M N f
      change X ◁ f.f ≫ 𝟙 _ = 𝟙 _ ≫ (𝟙 X ⊗ₘ f.f)
      simp
    μₗ_associativity := by
      intro X Y M
      change 𝟙 _ ≫ (α_ X Y M.A).hom = (α_ X Y M.A).hom ≫ X ◁ 𝟙 _ ≫ 𝟙 _
      simp
    μₗ_unitality := by
      intro M
      change (λ_ M.A).hom = 𝟙 _ ≫ (λ_ M.A).hom
      simp }
  letI (X : C) (M : RightModules (Mon.trivial C).X) : IsIso (μₗ U X M) :=
    inferInstanceAs (IsIso (𝟙 (X ⊗ M.A)))
  exact leftLinearOfIsIso (C := C) U

/-- The unit axiom forces the right action to be the right unitor. -/
theorem unitAction (M : RightModules (Mon.trivial C).X) : M.a = (ρ_ M.A).hom := by
  have h := M.action.unit
  change M.A ◁ 𝟙 (𝟙_ C) ≫ M.a = (ρ_ M.A).hom at h
  simpa using h

/-- Forgetting the unique right action of the unit is a module equivalence. -/
def unitModuleEquivalence : ModuleEquivalence C (RightModules (Mon.trivial C).X) C where
  toFunctor := U
  linear := forgetUnitLinear C
  isEquivalence := {
    full := ⟨by
      intro M N f
      refine ⟨⟨f, ?_⟩, rfl⟩
      change f ▷ (𝟙_ C) ≫ N.a = M.a ≫ f
      rw [unitAction, unitAction]
      exact rightUnitor_naturality f⟩
    essSurj := ⟨fun Y => ⟨(rightModuleMonad (Mon.trivial C).X).free.obj Y, ⟨ρ_ Y⟩⟩⟩ }


end CatLib.ModuleInternalHom
