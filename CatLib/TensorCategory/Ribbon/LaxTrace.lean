/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:36:14 +08:00
-/
module

public import CatLib.TensorCategory.Ribbon.RibbonTrace

/-! # Computing ribbon traces along a lax braided tensor functor

A cup and cap satisfying just the triangle on `X` compute traces on `X`.
When a tensorator has a section compatible with contraction, the ambient
closure of a lifted morphism is obtained by composing its original closure
with the unit and a form `F(𝟙) ⟶ 𝟙`.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory BraidedCategory Functor.LaxMonoidal
namespace CatLib.RibbonStructure
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  [Category* D] [MonoidalCategory D] [BraidedCategory D] [RigidCategory D]

/-- One triangle identity suffices to compute the trace with a chosen cup and cap. -/
theorem trace_eq_closure_of_triangle (r : RibbonStructure C) {X Y : C}
    (u : 𝟙_ C ⟶ X ⊗ Y) (v : Y ⊗ X ⟶ 𝟙_ C)
    (snake : u ▷ X ≫ (α_ X Y X).hom ≫ X ◁ v ≫ (ρ_ X).hom = (λ_ X).hom)
    (f : X ⟶ X) :
    (r.trace f).asHom = u ≫ (f ≫ r.θ.hom.app X) ▷ Y ≫ (β_ X Y).hom ≫ v := by
  let g := tensorRightHomEquiv Y X (Xᘁ : C) (𝟙_ C) v ≫ (λ_ _).hom
  have cap : g ▷ X ≫ ε_ X (Xᘁ) = v := by
    apply (tensorRightHomEquiv Y X (Xᘁ : C) (𝟙_ C)).injective
    rw [tensorRightHomEquiv_whiskerRight_comp_evaluation]
    simp only [g, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have cup : u ≫ X ◁ g = η_ X (Xᘁ) := by
    apply (tensorRightHomEquiv (𝟙_ C) X (Xᘁ : C) X).symm.injective
    change (u ≫ X ◁ g) ▷ X ≫ _ = η_ X (Xᘁ) ▷ X ≫ _ ≫ _ ≫ _
    rw [comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc,
      ← whiskerLeft_comp_assoc, cap, snake, ExactPairing.evaluation_coevaluation_assoc]
    simp
  rw [r.trace_eq_closure, ← cup, Category.assoc, whisker_exchange_assoc]
  erw [braiding_naturality_right_assoc X g, cap]

/-- A section `j` of the tensorator and a form `t` satisfying the contraction
identity transport a ribbon trace by `tr(F f) = ε ≫ F(tr f) ≫ t`. -/
theorem trace_laxBraided (r : RibbonStructure C) (s : RibbonStructure D) (F : C ⥤ D)
    [F.LaxBraided] (X : C) (t : F.obj (𝟙_ C) ⟶ 𝟙_ D)
    (j : F.obj (X ⊗ (Xᘁ : C)) ⟶ F.obj X ⊗ F.obj (Xᘁ : C))
    (split : j ≫ μ F X (Xᘁ : C) = 𝟙 _)
    (contract : j ▷ F.obj X ≫ (α_ _ _ _).hom ≫
      F.obj X ◁ (μ F (Xᘁ : C) X ≫ F.map (ε_ X (Xᘁ)) ≫ t) ≫ (ρ_ _).hom =
      μ F (X ⊗ (Xᘁ : C)) X ≫
        F.map ((α_ X (Xᘁ : C) X).hom ≫ X ◁ ε_ X (Xᘁ) ≫ (ρ_ X).hom))
    (twist : F.map (r.θ.hom.app X) = s.θ.hom.app (F.obj X)) (f : X ⟶ X) :
    (s.trace (F.map f)).asHom = ε F ≫ F.map (r.trace f).asHom ≫ t := by
  let u := ε F ≫ F.map (η_ X (Xᘁ)) ≫ j
  let v := μ F (Xᘁ : C) X ≫ F.map (ε_ X (Xᘁ)) ≫ t
  have snake : u ▷ F.obj X ≫ (α_ _ _ _).hom ≫ F.obj X ◁ v ≫ (ρ_ _).hom =
      (λ_ (F.obj X)).hom := by
    simp only [u,v,comp_whiskerRight,Category.assoc]
    rw [contract, μ_natural_left_assoc, ← F.map_comp, ExactPairing.evaluation_coevaluation_assoc,
      Iso.inv_hom_id, Category.comp_id, ← left_unitality]
  rw [s.trace_eq_closure_of_triangle u v snake, r.trace_eq_closure]
  simp only [u,v,← twist,← F.map_comp f,Category.assoc]
  erw [← Functor.LaxBraided.braided_assoc (F := F), μ_natural_left_assoc,
    ← Category.assoc j, split, Category.id_comp]
  simp only [Functor.map_comp, Category.assoc]

end CatLib.RibbonStructure
