/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:36:05 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.UnitUniqueness
public import Mathlib.CategoryTheory.Monoidal.Functor

/-! # Recovering the unit comparison from an associative tensorator

Write `I = F(𝟙)`. A natural invertible tensorator `μ` transports the
triangle to maps `I ⊗ F(X) → F(X)` and `F(X) ⊗ I → F(X)`.
If `I ⊗ -` is fully faithful, its multiplication `I ⊗ I ≅ I` determines
the unique unit comparison compatible with both maps. In particular any
isomorphism `𝟙 ≅ I` suffices to complete `μ` to a strong monoidal functor.

See EGNO, *Tensor Categories*, §2.2, on the uniqueness of the tensor unit.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
namespace CatLib

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    (F : C ⥤ D) (ε : 𝟙_ D ≅ F.obj (𝟙_ C))
    (μ : ∀ X Y : C, F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y))
    (natural : ∀ {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y'),
      (F.map f ⊗ₘ F.map g) ≫ (μ Y Y').hom = (μ X X').hom ≫ F.map (f ⊗ₘ g))
    (associativity : ∀ X Y Z : C,
      (μ X Y).hom ▷ F.obj Z ≫ (μ (X ⊗ Y) Z).hom ≫ F.map (α_ X Y Z).hom =
        (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom ≫ F.obj X ◁ (μ Y Z).hom ≫
          (μ X (Y ⊗ Z)).hom)

include natural associativity

/-- The transported triangle needs associativity and naturality alone. -/
theorem tensorator_triangle (X Y : C) :
    (α_ (F.obj X) (F.obj (𝟙_ C)) (F.obj Y)).hom ≫
      F.obj X ◁ ((μ (𝟙_ C) Y).hom ≫ F.map (λ_ Y).hom) =
    ((μ X (𝟙_ C)).hom ≫ F.map (ρ_ X).hom) ▷ F.obj Y := by
  have hl : F.obj X ◁ F.map (λ_ Y).hom ≫ (μ X Y).hom =
      (μ X (𝟙_ C ⊗ Y)).hom ≫ F.map (X ◁ (λ_ Y).hom) := by
    simpa only [F.map_id, id_tensorHom] using natural (𝟙 X) (λ_ Y).hom
  have hr : F.map (ρ_ X).hom ▷ F.obj Y ≫ (μ X Y).hom =
      (μ (X ⊗ 𝟙_ C) Y).hom ≫ F.map ((ρ_ X).hom ▷ Y) := by
    simpa only [F.map_id, tensorHom_id] using natural (ρ_ X).hom (𝟙 Y)
  apply (cancel_mono (μ X Y).hom).mp
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc, hl, hr]
  simpa only [Category.assoc, ← F.map_comp, triangle] using
    congrArg (fun f ↦ f ≫ F.map (X ◁ (λ_ Y).hom)) (associativity X (𝟙_ C) Y).symm

/-- A fully faithful `F(𝟙) ⊗ -` suffices for existence and uniqueness of a unit
comparison satisfying both coherence axioms for the specified tensorator. -/
theorem existsUnique_tensorator_unit
    [(tensorLeft (F.obj (𝟙_ C))).Full] [(tensorLeft (F.obj (𝟙_ C))).Faithful] :
    ∃! u : 𝟙_ D ≅ F.obj (𝟙_ C),
      (∀ X, (λ_ (F.obj X)).hom = u.hom ▷ F.obj X ≫ (μ (𝟙_ C) X).hom ≫ F.map (λ_ X).hom) ∧
      (∀ X, (ρ_ (F.obj X)).hom = F.obj X ◁ u.hom ≫ (μ X (𝟙_ C)).hom ≫ F.map (ρ_ X).hom) := by
  let I := F.obj (𝟙_ C)
  let m : I ⊗ I ≅ I := μ (𝟙_ C) (𝟙_ C) ≪≫ F.mapIso (ρ_ (𝟙_ C))
  obtain ⟨e, he, _⟩ := existsUnique_unit_comparison m
  let : (tensorRight I).Faithful := Functor.Faithful.of_iso
    ((rightUnitorNatIso D).symm ≪≫ (tensoringRight D).mapIso e.symm)
  have hm : m.hom = I ◁ e.hom ≫ (ρ_ I).hom := by
    apply (cancel_mono e.hom).mp
    rw [he, tensorHom_def', Category.assoc, rightUnitor_naturality, Category.assoc]
  have left (X : C) :
      (μ (𝟙_ C) X).hom ≫ F.map (λ_ X).hom = e.hom ▷ F.obj X ≫ (λ_ (F.obj X)).hom := by
    apply (tensorLeft I).map_injective
    apply (cancel_epi (α_ I I (F.obj X)).hom).mp
    change (α_ I I (F.obj X)).hom ≫ I ◁ ((μ (𝟙_ C) X).hom ≫ F.map (λ_ X).hom) =
      (α_ I I (F.obj X)).hom ≫ I ◁ (e.hom ▷ F.obj X ≫ (λ_ (F.obj X)).hom)
    rw [tensorator_triangle F μ natural associativity, whiskerLeft_comp,
      ← associator_naturality_middle_assoc, triangle, ← comp_whiskerRight]
    exact congrArg (fun f ↦ f ▷ F.obj X) hm
  have right (X : C) :
      (μ X (𝟙_ C)).hom ≫ F.map (ρ_ X).hom = F.obj X ◁ e.hom ≫ (ρ_ (F.obj X)).hom := by
    apply (tensorRight I).map_injective
    change ((μ X (𝟙_ C)).hom ≫ F.map (ρ_ X).hom) ▷ I =
      (F.obj X ◁ e.hom ≫ (ρ_ (F.obj X)).hom) ▷ I
    rw [← tensorator_triangle F μ natural associativity, left, whiskerLeft_comp,
      ← associator_naturality_middle_assoc, triangle, comp_whiskerRight]
  have hl (X : C) :
      (λ_ (F.obj X)).hom = e.inv ▷ F.obj X ≫ (μ (𝟙_ C) X).hom ≫ F.map (λ_ X).hom := by
    rw [left, ← Category.assoc, ← comp_whiskerRight, e.inv_hom_id, id_whiskerRight, Category.id_comp]
  refine ⟨e.symm, ⟨hl, fun X ↦ ?_⟩, fun u hu ↦ ?_⟩
  · rw [right, Iso.symm_hom, ← Category.assoc, ← whiskerLeft_comp, e.inv_hom_id,
      whiskerLeft_id, Category.id_comp]
  · apply Iso.ext
    apply (tensorRight I).map_injective
    change u.hom ▷ I = e.inv ▷ I
    apply (cancel_mono ((μ (𝟙_ C) (𝟙_ C)).hom ≫ F.map (λ_ (𝟙_ C)).hom)).mp
    exact (hu.1 (𝟙_ C)).symm.trans (hl (𝟙_ C))

include ε

/-- Complete `μ` to monoidal data. The input `ε` witnesses that `F(𝟙)` is a unit.
The construction chooses the unique comparison compatible with `μ`. -/
def coreMonoidalOfAssociativity : F.CoreMonoidal := by
  let e : 𝟭 D ≅ tensorLeft (F.obj (𝟙_ C)) :=
    (leftUnitorNatIso D).symm ≪≫ (tensoringLeft D).mapIso ε
  letI : (tensorLeft (F.obj (𝟙_ C))).Full := Functor.Full.of_iso e
  letI : (tensorLeft (F.obj (𝟙_ C))).Faithful := Functor.Faithful.of_iso e
  let u := (existsUnique_tensorator_unit F μ natural associativity).exists
  exact {
    εIso := u.choose
    μIso := μ
    μIso_hom_natural_left := fun f X ↦ by
      simpa only [F.map_id, tensorHom_id] using natural f (𝟙 X)
    μIso_hom_natural_right := fun X f ↦ by
      simpa only [F.map_id, id_tensorHom] using natural (𝟙 X) f
    associativity := associativity
    left_unitality := u.choose_spec.1
    right_unitality := u.choose_spec.2 }

/-- Correcting the unit leaves every prescribed tensor comparison unchanged. -/
@[simp] theorem coreMonoidalOfAssociativity_μIso (X Y : C) :
    (coreMonoidalOfAssociativity F ε μ natural associativity).μIso X Y = μ X Y := rfl

/-- An associative invertible tensorator and an isomorphism `𝟙 ≅ F(𝟙)` give a
strong monoidal functor, without any fullness or faithfulness assumption on `F`. -/
theorem nonempty_monoidal_of_associativity : Nonempty F.Monoidal :=
  ⟨(coreMonoidalOfAssociativity F ε μ natural associativity).toMonoidal⟩

end CatLib
