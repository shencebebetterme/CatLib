/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 04:47:05 +08:00
-/
module

public import CatLib.CategoryTheory.Dagger.Norm
public import CatLib.CategoryTheory.OrthogonalIdempotent
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Orthogonal splittings in Hom-finite C*-categories

A monomorphism `i : X → Y` can be made isometric by an automorphism of
`X`. Consequently a self-adjoint idempotent in an idempotent-complete,
Hom-finite C*-category splits as `j j†` with `j†j = 1`.
-/

@[expose] public section
noncomputable section
namespace CatLib.CStarCategory
open CategoryTheory Limits
variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [CStarCategory C]

/-- A monomorphism admits an isometric parametrization of its image. Factor
`i†i = g†g`; then `g` is monic, hence invertible since `End(X)` is finite-dimensional. -/
theorem exists_isometric_mono {X Y : C} [FiniteDimensional ℂ (X ⟶ X)] (i : X ⟶ Y) [Mono i] :
    ∃ e : X ≅ X, (e.hom ≫ i) ≫ dagger (e.hom ≫ i) = 𝟙 X := by
  obtain ⟨g, hg⟩ := comp_dagger_positive i
  have : Mono g := Preadditive.mono_of_cancel_zero _ (fun z hz => by
    apply (cancel_mono i).mp
    rw [zero_comp, ← comp_dagger_eq_zero_iff]
    calc
      (z ≫ i) ≫ dagger (z ≫ i) = z ≫ (i ≫ dagger i) ≫ dagger z := by simp [Category.assoc]
      _ = (z ≫ g) ≫ dagger g ≫ dagger z := by rw [hg]; simp only [Category.assoc]
      _ = 0 := by rw [hz, zero_comp])
  let L := Linear.rightComp ℂ X g
  have inj : Function.Injective L := fun _ _ eq => (cancel_mono g).mp eq
  obtain ⟨r, hr⟩ := LinearMap.injective_iff_surjective.mp inj (𝟙 X)
  change r ≫ g = 𝟙 X at hr
  let e : X ≅ X := ⟨r, g, hr, (cancel_mono g).mp (by simp [Category.assoc, hr])⟩
  refine ⟨e, ?_⟩
  change (r ≫ i) ≫ dagger (r ≫ i) = _
  calc
    _ = r ≫ (i ≫ dagger i) ≫ dagger r := by simp [Category.assoc]
    _ = (r ≫ g) ≫ dagger (r ≫ g) := by rw [hg]; simp [Category.assoc]
    _ = _ := by simp [hr]

/-- An epimorphism onto a Hom-finite object admits a coisometric quotient
map with the same kernel, obtained by a target automorphism. -/
theorem exists_coisometric_epi {X Y : C} [FiniteDimensional ℂ (Y ⟶ Y)] (f : X ⟶ Y) [Epi f] :
    ∃ e : Y ≅ Y, dagger (f ≫ e.hom) ≫ (f ≫ e.hom) = 𝟙 Y := by
  have : Mono (dagger f) := ⟨fun a b eq => by
    have w := congrArg dagger eq
    simp only [DaggerCategory.dagger_comp, DaggerCategory.dagger_dagger, cancel_epi] at w
    simpa using congrArg dagger w⟩
  obtain ⟨i, h⟩ := exists_isometric_mono (dagger f)
  let e : Y ≅ Y := ⟨dagger i.hom, dagger i.inv,
    by rw [← DaggerCategory.dagger_comp, i.inv_hom_id, DaggerCategory.dagger_id],
    by rw [← DaggerCategory.dagger_comp, i.hom_inv_id, DaggerCategory.dagger_id]⟩
  exact ⟨e, by simpa only [e, DaggerCategory.dagger_comp, DaggerCategory.dagger_dagger] using h⟩

/-- Every orthogonal projector `p` splits as `j j†`, where `j` is an isometry. -/
theorem exists_orthogonal_splitting [IsIdempotentComplete C] [∀ X : C, FiniteDimensional ℂ (X ⟶ X)]
    {X : C} (p : X ⟶ X) (idem : p ≫ p = p) (sa : dagger p = p) :
    ∃ (Y : C) (j : Y ⟶ X), j ≫ dagger j = 𝟙 Y ∧ dagger j ≫ j = p := by
  obtain ⟨Y, i, r, ir, ri⟩ := IsIdempotentComplete.idempotents_split X p idem
  let : IsSplitMono i := ⟨⟨r, ir⟩⟩
  obtain ⟨e, hj⟩ := exists_isometric_mono i
  let j := e.hom ≫ i
  let s := r ≫ e.inv
  have sj : s ≫ j = p := by simp [j, s, ri]
  have js : j ≫ s = 𝟙 Y := by simp [j, s, reassoc_of% ir]
  have self : dagger j ≫ dagger s = s ≫ j := by rw [← DaggerCategory.dagger_comp, sj, sa]
  have eq : dagger j = s := by
    calc
      dagger j = dagger j ≫ (dagger s ≫ dagger j) := by rw [← DaggerCategory.dagger_comp, js]; simp
      _ = s ≫ j ≫ dagger j := by rw [← Category.assoc, self, Category.assoc]
      _ = s := by rw [show j ≫ dagger j = _ from hj, Category.comp_id]
  exact ⟨Y, j, hj, eq ▸ sj⟩
end CatLib.CStarCategory
