/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Lemmas.TensorCat.Functor
public import Canon.TensorCat.Centralizer.Subcategory
public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

@[expose] public section
/-! # Centralizers and braided functors -/

universe v₁ v₂ u₁ u₂

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory Functor.LaxMonoidal
  Functor.OplaxMonoidal

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] [BraidedCategory B]
  {M : Type u₂} [Category.{v₂} M] [MonoidalCategory M] [BraidedCategory M]

/-- A braided monoidal functor carries the double braiding of `X` and `Y` to the double
braiding of `F X` and `F Y`, conjugated by the tensorator of `F`. -/
theorem map_doubleBraiding (F : B ⥤ M) [F.Braided] (X Y : B) :
    F.map ((β_ X Y).hom ≫ (β_ Y X).hom) =
      δ F X Y ≫ ((β_ (F.obj X) (F.obj Y)).hom ≫ (β_ (F.obj Y) (F.obj X)).hom) ≫ μ F X Y := by
  simp only [Category.assoc, Functor.map_comp]
  rw [← Functor.LaxBraided.braided, ← Functor.LaxBraided.braided_assoc,
    Functor.Monoidal.δ_μ_assoc]

/-- A braided monoidal functor preserves the relation of centralizing. -/
theorem Centralize.map (F : B ⥤ M) [F.Braided] {X Y : B} (h : Centralize X Y) :
    Centralize (F.obj X) (F.obj Y) := by
  have h1 := map_doubleBraiding F X Y
  rw [h, F.map_id] at h1
  unfold Centralize
  have h2 : μ F X Y ≫ 𝟙 (F.obj (X ⊗ Y)) ≫ δ F X Y =
      μ F X Y ≫ (δ F X Y ≫ ((β_ (F.obj X) (F.obj Y)).hom ≫ (β_ (F.obj Y) (F.obj X)).hom) ≫
        μ F X Y) ≫ δ F X Y := by rw [h1]
  simp only [Category.id_comp, Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id,
    Functor.Monoidal.μ_δ_assoc] at h2
  exact h2.symm

/-- A faithful braided monoidal functor reflects the relation of centralizing. -/
theorem Centralize.of_map (F : B ⥤ M) [F.Braided] [F.Faithful] {X Y : B}
    (h : Centralize (F.obj X) (F.obj Y)) : Centralize X Y := by
  apply F.map_injective
  rw [map_doubleBraiding, h, F.map_id, Category.id_comp, Functor.Monoidal.δ_μ]

section Preadditive

variable [Preadditive B] [Preadditive M]

end Preadditive

/-- A faithful linear braided functor reflects the self-braiding `-𝟙`. -/
theorem braiding_self_eq_neg_id_of_map {k : Type*} [Ring k] [Preadditive B] [Linear k B]
    [Preadditive M] [Linear k M] (F : B ⥤ M) [F.Braided] [F.Faithful] [F.Additive] {X : B}
    (h : (β_ (F.obj X) (F.obj X)).hom = -𝟙 _) : (β_ X X).hom = -𝟙 _ := by
  apply F.map_injective
  have h1 := Functor.LaxBraided.braided (F := F) X X
  rw [h, Preadditive.neg_comp, Category.id_comp] at h1
  have h2 : F.map (β_ X X).hom = δ F X X ≫ μ F X X ≫ F.map (β_ X X).hom := by
    rw [Functor.Monoidal.δ_μ_assoc]
  rw [h2, h1, Preadditive.comp_neg, Functor.Monoidal.δ_μ, Functor.map_neg, F.map_id]

section Lift

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] [BraidedCategory A]

/-- The lift of a monoidal functor to a full monoidal subcategory that contains its image is
monoidal. -/
@[reducible]
noncomputable def liftMonoidal (P : ObjectProperty M) [P.IsMonoidal] (F : A ⥤ M) [F.Monoidal]
    (hF : ∀ X, P (F.obj X)) : (P.lift F hF).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := P.isoMk (Functor.Monoidal.εIso F)
      μIso := fun X Y => P.isoMk (Functor.Monoidal.μIso F X Y)
      μIso_hom_natural_left := fun f X => P.ι.map_injective (by simp)
      μIso_hom_natural_right := fun X f => P.ι.map_injective (by simp)
      associativity := fun X Y Z => P.ι.map_injective (by simp)
      left_unitality := fun X => P.ι.map_injective (by simp)
      right_unitality := fun X => P.ι.map_injective (by simp) }

end Lift

section DoubleBraidingScalar

variable {R : Type*} [Semiring R] [Preadditive B] [Linear R B] [Preadditive M] [Linear R M]

/-- A linear braided monoidal functor preserves the scalar by which a double braiding
acts. -/
theorem doubleBraiding_map_eq_smul (F : B ⥤ M) [F.Braided] [F.Additive] [F.Linear R]
    {X Y : B} {c : R} (h : (β_ X Y).hom ≫ (β_ Y X).hom = c • 𝟙 (X ⊗ Y)) :
    (β_ (F.obj X) (F.obj Y)).hom ≫ (β_ (F.obj Y) (F.obj X)).hom =
      c • 𝟙 (F.obj X ⊗ F.obj Y) := by
  have h1 := map_doubleBraiding F X Y
  rw [h, F.map_smul, F.map_id] at h1
  have h2 : μ F X Y ≫ (c • 𝟙 (F.obj (X ⊗ Y))) ≫ δ F X Y =
      μ F X Y ≫ (δ F X Y ≫ ((β_ (F.obj X) (F.obj Y)).hom ≫ (β_ (F.obj Y) (F.obj X)).hom) ≫
        μ F X Y) ≫ δ F X Y := by rw [h1]
  simp only [Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id,
    Functor.Monoidal.μ_δ_assoc, Linear.smul_comp, Linear.comp_smul, Category.id_comp] at h2
  exact h2.symm

omit [MonoidalCategory B] [BraidedCategory B] [Preadditive B] [Linear R B] in
/-- The scalar by which a double braiding acts depends only on the isomorphism classes of
the two objects. -/
theorem doubleBraiding_eq_smul_of_iso {X X' Y Y' : M} (e : X ≅ X') (e' : Y ≅ Y') {c : R}
    (h : (β_ X Y).hom ≫ (β_ Y X).hom = c • 𝟙 (X ⊗ Y)) :
    (β_ X' Y').hom ≫ (β_ Y' X').hom = c • 𝟙 (X' ⊗ Y') := by
  have h1 : (β_ X' Y').hom ≫ (β_ Y' X').hom =
      (e.inv ⊗ₘ e'.inv) ≫ ((β_ X Y).hom ≫ (β_ Y X).hom) ≫ (e.hom ⊗ₘ e'.hom) := by
    simp only [Category.assoc, BraidedCategory.braiding_naturality_assoc]
    rw [MonoidalCategory.tensorHom_comp_tensorHom, Iso.inv_hom_id, Iso.inv_hom_id,
      MonoidalCategory.tensorHom_id, MonoidalCategory.id_whiskerRight, Category.comp_id]
  rw [h1, h, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
    MonoidalCategory.tensorHom_comp_tensorHom, Iso.inv_hom_id, Iso.inv_hom_id,
    MonoidalCategory.tensorHom_id, MonoidalCategory.id_whiskerRight]

end DoubleBraidingScalar

end TensorCat
