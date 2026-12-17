/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:54:56 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.RelativeCenterTensor
public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing

/-! # Crossing the image of the unit and evaluation

For a relative half-braiding the unit axiom follows from the hexagon.
Naturality for evaluation can therefore be expressed using the ambient
exact pairing carried by a monoidal functor.
-/

@[expose] public section
noncomputable section
namespace CatLib.RelativeHalfBraiding
open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    {F : C ⥤ D} [F.Monoidal] {X : D} (b : RelativeHalfBraiding F X)

/-- A crossing past the image of the tensor unit is canonical. -/
theorem unit :
    (b.β (𝟙_ C)).hom ≫ η F ▷ X = X ◁ η F ≫ (ρ_ X).hom ≫ (λ_ X).inv := by
  let I := 𝟙_ C
  let U := F.obj I
  let c := (b.β I).hom
  have u : μ F I I ≫ F.map (λ_ I).hom = η F ▷ U ≫ (λ_ U).hom := by
    dsimp only [U, I]
    rw [Functor.LaxMonoidal.left_unitality F]
    simp only [← comp_whiskerRight_assoc, η_ε, id_whiskerRight, Category.id_comp]
  have h : X ◁ (η F ▷ U ≫ (λ_ U).hom) ≫ c =
      (α_ X U U).inv ≫ c ▷ U ≫ (α_ U X U).hom ≫ U ◁ c ≫
        (α_ U U X).inv ≫ (η F ▷ U ≫ (λ_ U).hom) ▷ X := by
    rw [← u, whiskerLeft_comp, comp_whiskerRight, Category.assoc, b.naturality,
      ← Category.assoc, ← μIso_hom, b.monoidal]
    simp only [Category.assoc]
    rfl
  have q : (X ◁ η F ≫ (ρ_ X).hom) ▷ U = (c ≫ η F ▷ X ≫ (λ_ X).hom) ▷ U := by
    apply (cancel_mono c).mp
    apply (cancel_epi (α_ X U U).inv).mp
    calc
      _ = X ◁ (η F ▷ U ≫ (λ_ U).hom) ≫ c := by monoidal
      _ = (α_ X U U).inv ≫ c ▷ U ⊗≫
            (U ◁ c ≫ η F ▷ (U ⊗ X)) ⊗≫ 𝟙 _ := by rw [h]; monoidal
      _ = _ := by rw [whisker_exchange]; monoidal
  have step := (X ⊗ U) ◁ ε F ≫= q
  rw [whisker_exchange, whisker_exchange, cancel_mono] at step
  have step := step =≫ (ρ_ X).hom
  rw [rightUnitor_naturality, rightUnitor_naturality, cancel_epi] at step
  apply (cancel_mono (λ_ X).hom).mp
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using step.symm

/-- The evaluation of the mapped pairing intertwines the two crossings. -/
theorem cross_evaluation (T Q : C) [ExactPairing T Q] :
    let := mapExactPairing F T Q
    (b.β Q).inv ▷ F.obj T ≫ (α_ X (F.obj Q) (F.obj T)).hom ≫
      X ◁ ε_ (F.obj T) (F.obj Q) ≫ (ρ_ X).hom =
      (α_ (F.obj Q) X (F.obj T)).hom ≫ F.obj Q ◁ (b.β T).hom ≫
        (α_ (F.obj Q) (F.obj T) X).inv ≫ ε_ (F.obj T) (F.obj Q) ▷ X ≫ (λ_ X).hom := by
  let := mapExactPairing F T Q
  have h : X ◁ ε_ (F.obj T) (F.obj Q) ≫ (ρ_ X).hom ≫ (λ_ X).inv =
      (crossTests (b.β Q) (b.β T)).hom ≫ ε_ (F.obj T) (F.obj Q) ▷ X := by
    change X ◁ (μ F Q T ≫ F.map (ε_ T Q) ≫ η F) ≫ _ =
      _ ≫ (μ F Q T ≫ F.map (ε_ T Q) ≫ η F) ▷ X
    simp only [whiskerLeft_comp, Category.assoc, ← b.unit, reassoc_of% b.naturality,
      comp_whiskerRight]
    rw [← Category.assoc, ← μIso_hom, b.monoidal]
    simp only [crossTests, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom, μIso_hom, Category.assoc]
  apply (cancel_epi ((b.β Q).hom ▷ F.obj T)).mp
  calc
    _ = (α_ X _ _).hom ≫ (X ◁ ε_ (F.obj T) (F.obj Q) ≫ (ρ_ X).hom ≫ (λ_ X).inv) ≫
        (λ_ X).hom := by simp [← comp_whiskerRight_assoc]
    _ = _ := by
      rw [h]
      simp only [crossTests, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
      monoidal

end CatLib.RelativeHalfBraiding
