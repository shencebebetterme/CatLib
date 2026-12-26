/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing
public import CatLib.TensorCategory.Ribbon.Balanced.Functor
public import CatLib.TensorCategory.Ribbon.Balanced.PartialTrace
public import CatLib.TensorCategory.Ribbon.Balanced.Spherical
public import CatLib.TensorCategory.Sliding

@[expose] public section
set_option backward.isDefEq.respectTransparency false
/-!
# Ribbon functors preserve dimensions

The dimension in a ribbon category is the loop of twist, braiding and evaluation of any dual, so a
ribbon functor carries it to the dimension of the image.
-/

open CategoryTheory MonoidalCategory ExactPairing Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CatLib.FusionCategory

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [RibbonStructure C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
  [RightRigidCategory D] [RibbonStructure D]

open ChosenRibbon (twist)

/-- The dimension may be computed with any dual. -/
theorem catDim_eq_loop (X X' : C) [p : ExactPairing X X'] :
    ChosenPivotal.dim X = η_ X X' ≫ (twist X).hom ▷ X' ≫ (β_ X X').hom ≫ ε_ X X' := by
  have h1 : η_ X X' = η_ X (Xᘁ : C) ≫
      X ◁ (rightDualIso (HasRightDual.exact : ExactPairing X (Xᘁ : C)) p).hom :=
    (CatLib.rightDualIso_coevaluation HasRightDual.exact p).symm
  have h2 : (rightDualIso (HasRightDual.exact : ExactPairing X (Xᘁ : C)) p).hom ▷ X ≫ ε_ X X' =
      ε_ X (Xᘁ : C) :=
    CatLib.rightDualIso_evaluation HasRightDual.exact p
  rw [h1, Category.assoc, whisker_exchange_assoc, BraidedCategory.braiding_naturality_right_assoc,
    h2]
  show η_ X Xᘁ ≫ pivotalEvaluation X = _
  rw [pivotalEvaluation_eq]

/-- A ribbon functor carries the dimension to the dimension of the image. -/
theorem IsRibbonFunctor.map_catDim {F : C ⥤ D} [F.Monoidal] (h : IsRibbonFunctor F) (X : C) :
    ε F ≫ F.map (ChosenPivotal.dim X) ≫ η F = ChosenPivotal.dim (F.obj X) := by
  let := CatLib.mapExactPairing F X (Xᘁ : C)
  rw [catDim_eq_loop X (Xᘁ : C), catDim_eq_loop (F.obj X) (F.obj (Xᘁ : C))]
  show _ = (ε F ≫ F.map (η_ X Xᘁ) ≫ δ F X Xᘁ) ≫ (twist (F.obj X)).hom ▷ F.obj Xᘁ ≫
    (β_ (F.obj X) (F.obj Xᘁ)).hom ≫ μ F Xᘁ X ≫ F.map (ε_ X Xᘁ) ≫ η F
  have ht : F.map (twist X).hom = (twist (F.obj X)).hom := h.map_twist X
  rw [← ht, reassoc_of% (h.map_braiding X Xᘁ).symm]
  simp only [Category.assoc, μ_natural_left_assoc, Functor.Monoidal.δ_μ_assoc, Functor.map_comp]

end CatLib.FusionCategory
