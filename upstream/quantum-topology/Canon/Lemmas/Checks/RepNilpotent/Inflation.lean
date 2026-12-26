/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Representations of a quotient group as representations of the group.
-/
public import Canon.Lemmas.TensorCat.SubcategoryLift
public import Mathlib.RepresentationTheory.FDRep

@[expose] public section
/-! # Representations of a quotient group -/

open CategoryTheory MonoidalCategory

namespace Checks.RepNilpotent

universe u

section Restriction

variable (V : Type*) [Category V] [MonoidalCategory V] {G H : Type*} [Monoid G] [Monoid H]
  (f : G →* H)

/-- Restriction of actions along a homomorphism is a monoidal functor, with identities as its
structure maps. -/
@[instance_reducible]
def resMonoidal : (Action.res V f).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Action.mkIso (Iso.refl _) fun g => by
        change ((𝟙_ (Action V G)).ρ g).asHom ≫ 𝟙 _ = 𝟙 _ ≫ ((𝟙_ (Action V H)).ρ (f g)).asHom
        simp
      μIso := fun X Y => Action.mkIso (Iso.refl _) fun g => by
        change (((Action.res V f).obj X ⊗ (Action.res V f).obj Y).ρ g).asHom ≫ 𝟙 _ =
          𝟙 _ ≫ ((X ⊗ Y).ρ (f g)).asHom
        rw [Category.comp_id, Category.id_comp]
        rfl
      μIso_hom_natural_left := fun _ _ => by ext; dsimp [Action.res, Action.mkIso]; simp
      μIso_hom_natural_right := fun _ _ => by ext; dsimp [Action.res, Action.mkIso]; simp
      associativity := fun _ _ _ => by ext; dsimp [Action.res, Action.mkIso]; simp
      left_unitality := fun _ => by ext; dsimp [Action.res, Action.mkIso]; simp
      right_unitality := fun _ => by ext; dsimp [Action.res, Action.mkIso]; simp }

end Restriction

attribute [local instance] resMonoidal

variable {k G : Type u} [Field k] [Group G]

end Checks.RepNilpotent
