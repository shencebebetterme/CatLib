/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Center.Fusion
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

@[expose] public section
set_option backward.isDefEq.respectTransparency false
/-!
# Monoidal functors to the Drinfeld centre

A functor to the Drinfeld centre is monoidal as soon as its composite with the forgetful functor is
monoidal, with structure morphisms that commute with the half-braidings.

## Main definitions and results

* `CatLib.TensorCategory.Center.coreMonoidalOfForget`: the monoidal structure.
* `CategoryTheory.NatTrans.isMonoidal_of_tensor`: an isomorphism of monoidal functors that respects
  tensor products respects units.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe v u v₁ u₁

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] {C : Type u} [Category.{v} C]
  [MonoidalCategory C]

namespace CatLib.TensorCategory.Center
open CategoryTheory.Center

/-- An isomorphism of central objects from one of the underlying objects that commutes with the
half-braidings. -/
noncomputable def isoOfUnderlying {X Y : Center C} (e : (Center.forget C).obj X ≅ (Center.forget C).obj Y)
    (comm : ∀ U : C, e.hom ▷ U ≫ (Y.2.β U).hom = (X.2.β U).hom ≫ U ◁ e.hom) :
    X ≅ Y :=
  @Center.isoMk C _ _ X Y ⟨e.hom, comm⟩ (inferInstanceAs (IsIso e.hom))

/-- A functor to the Drinfeld centre is monoidal when its composite with the forgetful functor is,
with structure morphisms that commute with the half-braidings. -/
noncomputable def coreMonoidalOfForget (F : A ⥤ Center C) [(F ⋙ Center.forget C).Monoidal]
    (hε : ∀ U : C, ε (F ⋙ Center.forget C) ▷ U ≫ ((F.obj (𝟙_ A)).2.β U).hom =
      ((𝟙_ (Center C)).2.β U).hom ≫ U ◁ ε (F ⋙ Center.forget C))
    (hμ : ∀ (a b : A) (U : C), μ (F ⋙ Center.forget C) a b ▷ U ≫ ((F.obj (a ⊗ b)).2.β U).hom =
      ((F.obj a ⊗ F.obj b).2.β U).hom ≫ U ◁ μ (F ⋙ Center.forget C) a b) : F.CoreMonoidal where
  εIso := isoOfUnderlying (X := 𝟙_ (Center C)) (Functor.Monoidal.εIso (F ⋙ Center.forget C)) hε
  μIso a b := isoOfUnderlying (X := F.obj a ⊗ F.obj b) (Functor.Monoidal.μIso (F ⋙ Center.forget C) a b) (hμ a b)
  μIso_hom_natural_left f b := (Center.forget _).map_injective (μ_natural_left (F ⋙ Center.forget C) f b)
  μIso_hom_natural_right a f := (Center.forget _).map_injective (μ_natural_right (F ⋙ Center.forget C) a f)
  associativity a b c := (Center.forget _).map_injective (associativity (F ⋙ Center.forget C) a b c)
  left_unitality a := (Center.forget _).map_injective (left_unitality (F ⋙ Center.forget C) a)
  right_unitality a := (Center.forget _).map_injective (right_unitality (F ⋙ Center.forget C) a)

end CatLib.TensorCategory.Center

/-- The unit of a monoidal functor is compatible with the unitor of the unit. -/
theorem CategoryTheory.Functor.Monoidal.ε_tensor_ε_comp_μ (F : A ⥤ C) [F.Monoidal] :
    (ε F ⊗ₘ ε F) ≫ μ F (𝟙_ A) (𝟙_ A) ≫ F.map (λ_ (𝟙_ A)).hom = (λ_ (𝟙_ C)).hom ≫ ε F := by
  rw [tensorHom_def', Category.assoc, ← Functor.LaxMonoidal.left_unitality,
    leftUnitor_naturality]

/-- An isomorphism of monoidal functors that respects tensor products respects units. -/
theorem CategoryTheory.NatTrans.isMonoidal_of_tensor {F G : A ⥤ C} [F.Monoidal] [G.Monoidal]
    (e : F ≅ G) (h : ∀ X Y, μ F X Y ≫ e.hom.app (X ⊗ Y) =
      (e.hom.app X ⊗ₘ e.hom.app Y) ≫ μ G X Y) : NatTrans.IsMonoidal e.hom where
  tensor := h
  unit := by
    obtain ⟨u, hi, hε⟩ : ∃ u : 𝟙_ C ⟶ 𝟙_ C, IsIso u ∧ ε F ≫ e.hom.app (𝟙_ A) = u ≫ ε G :=
      ⟨ε F ≫ e.hom.app (𝟙_ A) ≫ η G, inferInstance, by simp⟩
    have hu : u ≫ u = u := by
      rw [← cancel_mono (ε G), ← cancel_epi (λ_ (𝟙_ C)).hom, Category.assoc]
      calc (λ_ (𝟙_ C)).hom ≫ u ≫ u ≫ ε G = (u ⊗ₘ u) ≫ (λ_ (𝟙_ C)).hom ≫ ε G := by
            rw [tensorHom_def, Category.assoc, leftUnitor_naturality_assoc,
              MonoidalCategory.unitors_equal, rightUnitor_naturality_assoc]
        _ = ((u ≫ ε G) ⊗ₘ (u ≫ ε G)) ≫ μ G _ _ ≫ G.map (λ_ (𝟙_ A)).hom := by
            rw [← Functor.Monoidal.ε_tensor_ε_comp_μ, ← tensorHom_comp_tensorHom, Category.assoc]
        _ = (ε F ⊗ₘ ε F) ≫ μ F _ _ ≫ F.map (λ_ (𝟙_ A)).hom ≫ e.hom.app (𝟙_ A) := by
            rw [← hε, ← tensorHom_comp_tensorHom, Category.assoc, ← reassoc_of% (h (𝟙_ A) (𝟙_ A)),
              e.hom.naturality]
        _ = (λ_ (𝟙_ C)).hom ≫ u ≫ ε G := by
            rw [← hε, ← Category.assoc (μ F _ _), ← Category.assoc,
              Functor.Monoidal.ε_tensor_ε_comp_μ, Category.assoc]
    rw [hε, (cancel_epi u).1 (hu.trans (Category.comp_id u).symm), Category.id_comp]
