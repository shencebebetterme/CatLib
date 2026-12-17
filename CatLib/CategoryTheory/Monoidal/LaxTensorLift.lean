/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 02:02:16 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Subcategory

/-! # Detecting tensor functor coherence along a lax monoidal functor

For `G : C ⥤ D` and faithful lax monoidal `U : D ⥤ E`, suppose the
composite has tensorators `μ_H = U(μ_G) ∘ μ_U`. Epimorphic tensorators
of `U` allow the coherence of `H` to descend to `G`.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
  (G : C ⥤ D) (U : D ⥤ E) [U.LaxMonoidal] [U.Faithful]
  [∀ X Y, Epi (μ U X Y)] [∀ X Y Z, Epi (μ U X Y ▷ U.obj Z)]

/-- Lift the lax monoidal structure on `G ⋙ U` from factorizations of its
unit and tensorators through those of `U`. -/
@[instance_reducible] def laxMonoidalOfComposite [(G ⋙ U).LaxMonoidal]
    (e : 𝟙_ D ⟶ G.obj (𝟙_ C)) (m : ∀ X Y, G.obj X ⊗ G.obj Y ⟶ G.obj (X ⊗ Y))
    (unit : ε U ≫ U.map e = ε (G ⋙ U))
    (tensor : ∀ X Y, μ U (G.obj X) (G.obj Y) ≫ U.map (m X Y) = μ (G ⋙ U) X Y) :
    G.LaxMonoidal where
  ε := e
  μ := m
  μ_natural_left {X Y} f Z := by
    apply U.map_injective
    apply (cancel_epi (μ U (G.obj X) (G.obj Z))).mp
    rw [Functor.map_comp, ← μ_natural_left_assoc, tensor, Functor.map_comp, reassoc_of% tensor]
    exact μ_natural_left (G ⋙ U) f Z
  μ_natural_right {Y Z} X f := by
    apply U.map_injective
    apply (cancel_epi (μ U (G.obj X) (G.obj Y))).mp
    rw [Functor.map_comp, ← μ_natural_right_assoc, tensor, Functor.map_comp, reassoc_of% tensor]
    exact μ_natural_right (G ⋙ U) X f
  associativity X Y Z := by
    apply U.map_injective
    apply (cancel_epi (μ U (G.obj X ⊗ G.obj Y) (G.obj Z))).mp
    apply (cancel_epi (μ U (G.obj X) (G.obj Y) ▷ U.obj (G.obj Z))).mp
    simp only [Functor.map_comp]
    rw [← μ_natural_left_assoc, ← comp_whiskerRight_assoc, tensor, reassoc_of% tensor,
      Functor.LaxMonoidal.associativity_assoc, ← μ_natural_right_assoc,
      ← whiskerLeft_comp_assoc, tensor, tensor]
    exact Functor.LaxMonoidal.associativity (G ⋙ U) X Y Z
  left_unitality X := by
    apply (cancel_epi (λ_ (G.obj X)).inv).mp
    apply U.map_injective
    apply (cancel_epi (λ_ (U.obj (G.obj X))).hom).mp
    simp only [Functor.map_comp, ← left_unitality_inv, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← μ_natural_left_assoc, ← comp_whiskerRight_assoc, unit, reassoc_of% tensor]
    exact (left_unitality U (G.obj X)).symm.trans (left_unitality (G ⋙ U) X)
  right_unitality X := by
    apply (cancel_epi (ρ_ (G.obj X)).inv).mp
    apply U.map_injective
    apply (cancel_epi (ρ_ (U.obj (G.obj X))).hom).mp
    simp only [Functor.map_comp, ← right_unitality_inv, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← μ_natural_right_assoc, ← whiskerLeft_comp_assoc, unit, reassoc_of% tensor]
    exact (right_unitality U (G.obj X)).symm.trans (right_unitality (G ⋙ U) X)

/-- Corestricting a strong monoidal functor to a full monoidal subcategory
uses the original unit and tensor isomorphisms. -/
@[instance_reducible] def monoidalLift {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] (P : ObjectProperty D) [P.IsMonoidal]
    (F : C ⥤ D) [F.Monoidal] (h : ∀ X, P (F.obj X)) : (P.lift F h).Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := P.isoMk (Functor.Monoidal.εIso F)
    μIso := fun X Y => P.isoMk (Functor.Monoidal.μIso F X Y)
    μIso_hom_natural_left := fun f Y => P.hom_ext (μ_natural_left F f Y)
    μIso_hom_natural_right := fun X f => P.hom_ext (μ_natural_right F X f)
    associativity := fun X Y Z => P.hom_ext (Functor.LaxMonoidal.associativity F X Y Z)
    left_unitality := fun X => P.hom_ext (Functor.LaxMonoidal.left_unitality F X)
    right_unitality := fun X => P.hom_ext (Functor.LaxMonoidal.right_unitality F X) }

end CatLib
