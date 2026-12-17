/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:43:16 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.CompletedRestriction

/-! # Detecting monoidal transformations after additive idempotent completion

The singleton generators suffice for checking the monoidal equations.
Apply joint epimorphy in each argument of the tensor product, using
additivity in both variables. Consequently a monoidal isomorphism of
restrictions extends to a monoidal isomorphism.
-/

@[expose] public section
noncomputable section
namespace CatLib.AdditiveEnvelope
open CategoryTheory Limits Idempotents MonoidalCategory Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

section
variable {C B D : Type*} [Category* C] [Category* B] [Category* D]
    [MonoidalCategory C] [MonoidalCategory B] [MonoidalCategory D]
    {J : C ⥤ B} [J.Monoidal] {F G : B ⥤ D} [F.Monoidal] [G.Monoidal]
    (α : J ⋙ F ≅ J ⋙ G) [hα : α.hom.IsMonoidal]
    (β : F ⟶ G) (e : ∀ x, β.app (J.obj x) = α.hom.app x)

include e hα in
theorem unit_of_restriction : ε F ≫ β.app (𝟙_ B) = ε G := by
  apply (cancel_mono (G.map (ε J))).mp
  rw [Category.assoc, ← β.naturality, e]
  rw [← Category.assoc]
  exact hα.unit

include e hα in
theorem tensor_of_restriction (x y : C) :
    μ F (J.obj x) (J.obj y) ≫ β.app (J.obj x ⊗ J.obj y) =
      (β.app (J.obj x) ⊗ₘ β.app (J.obj y)) ≫ μ G (J.obj x) (J.obj y) := by
  apply (cancel_mono (G.map (μ J x y))).mp
  rw [Category.assoc, ← β.naturality, e, e, e, Category.assoc, ← Category.assoc (μ F _ _)]
  exact hα.tensor x y

end

universe v
variable {C D : Type (v+1)} [Category.{v} C] [Category.{v} D]
    [Preadditive C] [Preadditive D] [MonoidalCategory C] [MonoidalCategory D]
    [MonoidalPreadditive C] [MonoidalPreadditive D]
    {F G : Karoubi (Mat_ C) ⥤ D} [F.Additive] [G.Additive] [F.Monoidal] [G.Monoidal]

omit [G.Additive] in
theorem monoidal_of_restriction (α : inclusion C ⋙ F ≅ inclusion C ⋙ G)
    [α.hom.IsMonoidal] (β : F ⟶ G) (e : ∀ x, β.app ((inclusion C).obj x) = α.hom.app x) :
    β.IsMonoidal where
  unit := unit_of_restriction α β e
  tensor X Y := by
    apply complete_hom_ext (F ⋙ tensorRight (F.obj Y)) (X := X)
    intro x i
    apply complete_hom_ext (F ⋙ tensorLeft (F.obj ((inclusion C).obj x))) (X := Y)
    intro y j
    change F.obj _ ◁ F.map j ≫ F.map i ▷ F.obj Y ≫ _ =
      F.obj _ ◁ F.map j ≫ F.map i ▷ F.obj Y ≫ _
    simp only [← tensorHom_def'_assoc, μ_natural_assoc, β.naturality]
    rw [← Category.assoc, tensor_of_restriction α β e x y]
    rw [Category.assoc, ← μ_natural, ← Category.assoc, ← Category.assoc, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, β.naturality, β.naturality]

/-- Monoidal isomorphisms extend from generators without choosing
splittings compatible with tensor products. -/
theorem extend_monoidal_iso [HasFiniteBiproducts D]
    (α : inclusion C ⋙ F ≅ inclusion C ⋙ G) [α.hom.IsMonoidal] :
    ∃ β : F ≅ G, β.hom.IsMonoidal ∧ ∀ x, β.hom.app ((inclusion C).obj x) = α.hom.app x := by
  obtain ⟨β,hβ⟩ := extend_iso (F := F) (G := G) α
  exact ⟨β,monoidal_of_restriction α β.hom hβ,hβ⟩

end CatLib.AdditiveEnvelope
