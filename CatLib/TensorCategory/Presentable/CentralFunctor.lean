/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Monoidal functors of two variables into a braided category, and the canonical functor from
the square of a braided category to its Drinfeld centre.
-/
public import CatLib.CategoryTheory.Abelian.DeligneProduct.ProductFunctor
public import CatLib.CategoryTheory.Linear.Exact
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Limits.Yoneda
public import Mathlib.CategoryTheory.Linear.Yoneda
public import Mathlib.CategoryTheory.Monoidal.Action.Basic
public import Mathlib.CategoryTheory.Monoidal.Action.End
public import Mathlib.CategoryTheory.Monoidal.Center
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.ObjectProperty.ColimitsClosure
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.CategoryTheory.Presentable.LocallyPresentable
public import Mathlib.CategoryTheory.Presentable.StrongGenerator
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section
/-! # Functors of two variables to a braided category and to the Drinfeld centre -/

universe v₁ v₂ v₃ u₁ u₂ u₃ v u

namespace PrTensorLemmas

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

section ProdTensor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {Z : Type u₃} [Category.{v₃} Z] [MonoidalCategory Z] [BraidedCategory Z]
  (F : C ⥤ Z) (G : D ⥤ Z) [F.Monoidal] [G.Monoidal]

/-- For monoidal functors `F` and `G` into a braided category, the functor
`(X, Y) ↦ F X ⊗ G Y` restricts on the first factor to `F`: `F X ⊗ G 𝟙 ≅ F X ⊗ 𝟙 ≅ F X`. -/
noncomputable def sectLCompProdCompTensorIso :
    Prod.sectL C (𝟙_ D) ⋙ F.prod G ⋙ tensor Z ≅ F :=
  NatIso.ofComponents
    (fun X => whiskerLeftIso (F.obj X) (Functor.Monoidal.εIso G).symm ≪≫ ρ_ (F.obj X))
    (by
      intro X X' f
      change (F.map f ⊗ₘ G.map (𝟙 (𝟙_ D))) ≫ (F.obj X' ◁ η G) ≫ (ρ_ (F.obj X')).hom =
        ((F.obj X ◁ η G) ≫ (ρ_ (F.obj X)).hom) ≫ F.map f
      rw [G.map_id, tensorHom_id, ← whisker_exchange_assoc, rightUnitor_naturality,
        Category.assoc])

/-- For monoidal functors `F` and `G` into a braided category, the functor
`(X, Y) ↦ F X ⊗ G Y` restricts on the second factor to `G`: `F 𝟙 ⊗ G Y ≅ 𝟙 ⊗ G Y ≅ G Y`. -/
noncomputable def sectRCompProdCompTensorIso :
    Prod.sectR (𝟙_ C) D ⋙ F.prod G ⋙ tensor Z ≅ G :=
  NatIso.ofComponents
    (fun Y => whiskerRightIso (Functor.Monoidal.εIso F).symm (G.obj Y) ≪≫ λ_ (G.obj Y))
    (by
      intro Y Y' g
      change (F.map (𝟙 (𝟙_ C)) ⊗ₘ G.map g) ≫ (η F ▷ G.obj Y') ≫ (λ_ (G.obj Y')).hom =
        ((η F ▷ G.obj Y) ≫ (λ_ (G.obj Y)).hom) ≫ G.map g
      rw [F.map_id, id_tensorHom, whisker_exchange_assoc, leftUnitor_naturality,
        Category.assoc])

omit [BraidedCategory Z] in
/-- A monoidal functor carries the left unitor of the unit object, after its tensor
constraint and before its counit, to the left unitor of the unit object. -/
theorem μ_map_leftUnitor_η : μ G (𝟙_ D) (𝟙_ D) ≫ G.map (λ_ (𝟙_ D)).hom ≫ η G =
    (η G ⊗ₘ η G) ≫ (λ_ (𝟙_ Z)).hom := by
  have h := Functor.LaxMonoidal.left_unitality G (𝟙_ D)
  have h' : μ G (𝟙_ D) (𝟙_ D) ≫ G.map (λ_ (𝟙_ D)).hom =
      (η G ▷ G.obj (𝟙_ D)) ≫ (λ_ (G.obj (𝟙_ D))).hom := by
    rw [h, ← comp_whiskerRight_assoc, Functor.Monoidal.η_ε, id_whiskerRight,
      Category.id_comp]
  rw [← Category.assoc, h', Category.assoc, ← leftUnitor_naturality, tensorHom_def,
    Category.assoc]

/-- The isomorphism `sectLCompProdCompTensorIso F G` is monoidal, for a monoidal structure
on `X ↦ (X, 𝟙)` whose unit constraint is the identity and whose tensor constraint is the
left unitor of the unit object in the second component. -/
theorem isMonoidal_sectLCompProdCompTensorIso [(Prod.sectL C (𝟙_ D)).Monoidal]
    (hε : ε (Prod.sectL C (𝟙_ D)) = 𝟙 _)
    (hμ : ∀ X Y : C, μ (Prod.sectL C (𝟙_ D)) X Y = Prod.mkHom (𝟙 (X ⊗ Y)) (λ_ (𝟙_ D)).hom) :
    NatTrans.IsMonoidal (sectLCompProdCompTensorIso F G).hom where
  unit := by
    have e1 : ε (Prod.sectL C (𝟙_ D) ⋙ F.prod G ⋙ tensor Z) =
        (λ_ (𝟙_ Z)).inv ≫ (ε F ⊗ₘ ε G) := by
      rw [Functor.LaxMonoidal.comp_ε, hε, Functor.LaxMonoidal.comp_ε]
      erw [CategoryTheory.Functor.map_id, Category.comp_id]
      rfl
    rw [e1]
    change ((λ_ (𝟙_ Z)).inv ≫ (ε F ⊗ₘ ε G)) ≫
      (F.obj (𝟙_ C) ◁ η G) ≫ (ρ_ (F.obj (𝟙_ C))).hom = ε F
    rw [Category.assoc, tensorHom_def, Category.assoc, ← whiskerLeft_comp_assoc,
      Functor.Monoidal.ε_η, whiskerLeft_id, Category.id_comp, rightUnitor_naturality,
      ← unitors_equal, Iso.inv_hom_id_assoc]
  tensor X Y := by
    have e1 : μ (Prod.sectL C (𝟙_ D) ⋙ F.prod G ⋙ tensor Z) X Y =
        (tensorμ (F.obj X) (G.obj (𝟙_ D)) (F.obj Y) (G.obj (𝟙_ D)) ≫
          (μ F X Y ⊗ₘ μ G (𝟙_ D) (𝟙_ D))) ≫ (F.map (𝟙 (X ⊗ Y)) ⊗ₘ G.map (λ_ (𝟙_ D)).hom) := by
      rw [Functor.LaxMonoidal.comp_μ, hμ, Functor.LaxMonoidal.comp_μ]
      rfl
    rw [e1]
    change ((tensorμ (F.obj X) (G.obj (𝟙_ D)) (F.obj Y) (G.obj (𝟙_ D)) ≫
        (μ F X Y ⊗ₘ μ G (𝟙_ D) (𝟙_ D))) ≫ (F.map (𝟙 (X ⊗ Y)) ⊗ₘ G.map (λ_ (𝟙_ D)).hom)) ≫
        (F.obj (X ⊗ Y) ◁ η G) ≫ (ρ_ (F.obj (X ⊗ Y))).hom =
      (((F.obj X ◁ η G) ≫ (ρ_ (F.obj X)).hom) ⊗ₘ ((F.obj Y ◁ η G) ≫ (ρ_ (F.obj Y)).hom)) ≫
        μ F X Y
    rw [F.map_id, Category.assoc, Category.assoc, ← id_tensorHom (F.obj (X ⊗ Y)) (η G),
      tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, Category.comp_id,
      Category.comp_id, Category.assoc, μ_map_leftUnitor_η]
    have h2 : (μ F X Y ⊗ₘ ((η G ⊗ₘ η G) ≫ (λ_ (𝟙_ Z)).hom)) =
        ((𝟙 (F.obj X) ⊗ₘ 𝟙 (F.obj Y)) ⊗ₘ (η G ⊗ₘ η G)) ≫
          ((F.obj X ⊗ F.obj Y) ◁ (λ_ (𝟙_ Z)).hom) ≫ (μ F X Y ▷ 𝟙_ Z) := by
      rw [id_tensorHom_id, ← tensorHom_def', tensorHom_comp_tensorHom, Category.id_comp]
    rw [h2, Category.assoc, ← tensorμ_natural_assoc, Category.assoc, rightUnitor_naturality,
      ← rightUnitor_monoidal_assoc, id_tensorHom, id_tensorHom, ← Category.assoc,
      tensorHom_comp_tensorHom]

/-- The isomorphism `sectRCompProdCompTensorIso F G` is monoidal, for a monoidal structure
on `Y ↦ (𝟙, Y)` whose unit constraint is the identity and whose tensor constraint is the
left unitor of the unit object in the first component. -/
theorem isMonoidal_sectRCompProdCompTensorIso [(Prod.sectR (𝟙_ C) D).Monoidal]
    (hε : ε (Prod.sectR (𝟙_ C) D) = 𝟙 _)
    (hμ : ∀ X Y : D, μ (Prod.sectR (𝟙_ C) D) X Y = Prod.mkHom (λ_ (𝟙_ C)).hom (𝟙 (X ⊗ Y))) :
    NatTrans.IsMonoidal (sectRCompProdCompTensorIso F G).hom where
  unit := by
    have e1 : ε (Prod.sectR (𝟙_ C) D ⋙ F.prod G ⋙ tensor Z) =
        (λ_ (𝟙_ Z)).inv ≫ (ε F ⊗ₘ ε G) := by
      rw [Functor.LaxMonoidal.comp_ε, hε, Functor.LaxMonoidal.comp_ε]
      erw [CategoryTheory.Functor.map_id, Category.comp_id]
      rfl
    rw [e1]
    change ((λ_ (𝟙_ Z)).inv ≫ (ε F ⊗ₘ ε G)) ≫
      (η F ▷ G.obj (𝟙_ D)) ≫ (λ_ (G.obj (𝟙_ D))).hom = ε G
    rw [Category.assoc, tensorHom_def', Category.assoc, ← comp_whiskerRight_assoc,
      Functor.Monoidal.ε_η, id_whiskerRight, Category.id_comp, leftUnitor_naturality,
      Iso.inv_hom_id_assoc]
  tensor X Y := by
    have e1 : μ (Prod.sectR (𝟙_ C) D ⋙ F.prod G ⋙ tensor Z) X Y =
        (tensorμ (F.obj (𝟙_ C)) (G.obj X) (F.obj (𝟙_ C)) (G.obj Y) ≫
          (μ F (𝟙_ C) (𝟙_ C) ⊗ₘ μ G X Y)) ≫ (F.map (λ_ (𝟙_ C)).hom ⊗ₘ G.map (𝟙 (X ⊗ Y))) := by
      rw [Functor.LaxMonoidal.comp_μ, hμ, Functor.LaxMonoidal.comp_μ]
      rfl
    rw [e1]
    change ((tensorμ (F.obj (𝟙_ C)) (G.obj X) (F.obj (𝟙_ C)) (G.obj Y) ≫
        (μ F (𝟙_ C) (𝟙_ C) ⊗ₘ μ G X Y)) ≫ (F.map (λ_ (𝟙_ C)).hom ⊗ₘ G.map (𝟙 (X ⊗ Y)))) ≫
        (η F ▷ G.obj (X ⊗ Y)) ≫ (λ_ (G.obj (X ⊗ Y))).hom =
      (((η F ▷ G.obj X) ≫ (λ_ (G.obj X)).hom) ⊗ₘ ((η F ▷ G.obj Y) ≫ (λ_ (G.obj Y)).hom)) ≫
        μ G X Y
    rw [G.map_id, Category.assoc, Category.assoc, ← tensorHom_id (η F) (G.obj (X ⊗ Y)),
      tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, Category.comp_id,
      Category.comp_id, Category.assoc, μ_map_leftUnitor_η]
    have h2 : (((η F ⊗ₘ η F) ≫ (λ_ (𝟙_ Z)).hom) ⊗ₘ μ G X Y) =
        ((η F ⊗ₘ η F) ⊗ₘ (𝟙 (G.obj X) ⊗ₘ 𝟙 (G.obj Y))) ≫
          ((λ_ (𝟙_ Z)).hom ▷ (G.obj X ⊗ G.obj Y)) ≫ (𝟙_ Z ◁ μ G X Y) := by
      rw [id_tensorHom_id, ← tensorHom_def, tensorHom_comp_tensorHom, Category.id_comp]
    rw [h2, Category.assoc, ← tensorμ_natural_assoc, Category.assoc, leftUnitor_naturality,
      ← leftUnitor_monoidal_assoc, tensorHom_id, tensorHom_id, ← Category.assoc,
      tensorHom_comp_tensorHom]

end ProdTensor

section ProdBraided

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
  {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E] [BraidedCategory E]
  {T : C × D ⥤ E} [T.Monoidal]

/-- The images of the two factors under a functor of two variables that is braided for the
direct product braiding centralize each other: the double braiding of `T (X, 𝟙)` and
`T (𝟙, Y)` is an identity. -/
theorem centralize_sectL_sectR (hT : CatLib.TensorCategory.IsProdBraided T) (X : C) (Y : D) :
    CatLib.TensorCategory.Centralize (T.obj (X, 𝟙_ D)) (T.obj (𝟙_ C, Y)) := by
  unfold CatLib.TensorCategory.Centralize
  have h1 := hT X (𝟙_ C) (𝟙_ D) Y
  have h2 := hT (𝟙_ C) X Y (𝟙_ D)
  have h3 : ((β_ (T.obj (X, 𝟙_ D)) (T.obj (𝟙_ C, Y))).hom ≫
      (β_ (T.obj (𝟙_ C, Y)) (T.obj (X, 𝟙_ D))).hom) ≫ μ T (X, 𝟙_ D) (𝟙_ C, Y) =
      𝟙 _ ≫ μ T (X, 𝟙_ D) (𝟙_ C, Y) := by
    rw [Category.assoc, ← h2, ← Category.assoc, ← h1, Category.assoc, ← T.map_comp]
    have h4 : Prod.mkHom (β_ X (𝟙_ C)).hom (β_ (𝟙_ D) Y).hom ≫
        Prod.mkHom (β_ (𝟙_ C) X).hom (β_ Y (𝟙_ D)).hom = 𝟙 ((X, 𝟙_ D) ⊗ (𝟙_ C, Y)) :=
      Prod.ext (CatLib.TensorCategory.centralize_unit_right X) (CatLib.TensorCategory.centralize_unit_left Y)
    rw [h4, T.map_id, Category.comp_id, Category.id_comp]
  exact (cancel_mono (μ T (X, 𝟙_ D) (𝟙_ C, Y))).mp h3

end ProdBraided

end PrTensorLemmas
