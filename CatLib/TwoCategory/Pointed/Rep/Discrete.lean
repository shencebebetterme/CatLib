/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:54:16 +08:00
-/
module

public import CatLib.TwoCategory.Pointed.Rep.Basic

/-! # The discrete group inside the split scalar 2-group

For trivial associator the map identifying every degree and taking
all (identity) arrows to the scalar one is strong monoidal.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Pointed
open CategoryTheory MonoidalCategory
universe u v
variable (k : Type u) [Field k] (G : Type v) [Group G]

/-- Vanishing anomaly. -/
theorem trivialAnomaly : IsAssociatorCocycle (fun _ _ _ : G => (1 : kˣ)) := by
  intro a b c d
  simp

/-- Include the ordinary symmetry group into the split 2-group. -/
def discreteEmbedding : Discrete G ⥤ SkeletalCocycle _ (trivialAnomaly k G) where
  obj X := ⟨X.as⟩
  map f := ⟨CategoricalGroupModel.ext (Discrete.eq_of_hom f), 1⟩
  map_id _ := rfl
  map_comp _ _ := CategoricalGroupModel.Hom.ext (one_mul (1 : kˣ)).symm

@[simp] theorem discreteEmbedding_scalar {X Y : Discrete G} (f : X ⟶ Y) :
    ((discreteEmbedding k G).map f).scalar = 1 := rfl

instance : (discreteEmbedding k G).Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := Iso.refl _
    μIso _ _ := Iso.refl _
    μIso_hom_natural_left := by intros; rfl
    μIso_hom_natural_right := by intros; rfl
    associativity := by intros; rfl
    left_unitality := by
      intro X
      apply CategoricalGroupModel.Hom.ext
      change (1 : kˣ)⁻¹ = 1 * (1 * 1)
      simp
    right_unitality := by
      intro X
      apply CategoricalGroupModel.Hom.ext
      change (1 : kˣ) = 1 * (1 * 1)
      simp }

end CatLib.TwoCategory.Pointed
