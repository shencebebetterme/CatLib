/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 21:44:39 +08:00
-/
module

public import CatLib.FusionCategory.Braid.Diagonal
public import CatLib.FusionCategory.Center.RelativeSupported
public import CatLib.FusionCategory.RelativeProduct.Projection

/-! # Self-crossings on the supported part of a central object -/

@[expose] public section
noncomputable section
namespace CatLib.DiagonalBraid
open CategoryTheory MonoidalCategory
open scoped Classical TensorProduct CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false

open ArtinBraid FusionCenter ClosedSimpleClasses Limits Functor.LaxMonoidal
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 1200000
variable {k : Type*} [Field k] [IsAlgClosed k] {D : Type*} [Category* D] [FusionCategory k D]
  [Fintype (SimpleClass D)] {S : ClosedSimpleClasses k D}

abbrev carrier (S : ClosedSimpleClasses k D) := Center.forget S.Category ⋙ S.property.ι

/-- Each supported summand of a central object carries a compatible
self-crossing if the summand is maximal for its fusion subcategory. -/
theorem crossing_supported (Z : Center D) (p : SupportedPart S.property Z.1) :
    ∃ W : Center S.Category, ∃ u : (carrier S).obj W ⟶ Z.1, ∃ v : Z.1 ⟶ (carrier S).obj W,
      (∀ {R : D}, S.property R → ∀ f : R ⟶ Z.1, f ≫ v ≫ u = f) ∧
      (carrier S).map (β_ W W).hom ≫ (u ⊗ₘ u) = (u ⊗ₘ u) ≫ (Z.2.β Z.1).hom := by
  let A := (RelativeCenter.restrict S.property.ι).obj Z
  let W := supportedCenterObj A p
  refine ⟨W,p.ι,S.projection p,?_,?_⟩
  · intro R hr f
    obtain ⟨g,rfl⟩ := p.factors hr f
    rw [Category.assoc,← Category.assoc p.ι,S.ι_projection,Category.id_comp]
  · have h : (carrier S).map (β_ W W).hom ≫ p.obj ◁ p.ι =
        p.ι ▷ p.obj ≫ (Z.2.β p.obj).hom := supportedCrossing_ι A p W.1
    conv_lhs => rw [tensorHom_def',← Category.assoc]
    erw [h,Category.assoc,← Z.2.naturality,← Category.assoc,← tensorHom_def]

variable {C : Type*} [Category* C] [FusionCategory k C] (T : C × C ⥤ D) [T.Monoidal]

theorem paired_crossing (Y : Center C) (W : Center S.Category)
    (u : (carrier S).obj W ⟶ ((Center.forget C) ⋙ Functor.diag C ⋙ T).obj Y)
    (eq : (carrier S).map (β_ W W).hom ≫ (u ⊗ₘ u) =
      (u ⊗ₘ u) ≫ μ T (Y.1,Y.1) (Y.1,Y.1) ≫
        T.map ((Y.2.β Y.1).hom ×ₘ (Y.2.β Y.1).hom) ≫
        Functor.OplaxMonoidal.δ T (Y.1,Y.1) (Y.1,Y.1)) :
    (carrier S).map (β_ W W).hom ≫ pairMap u u =
      pairMap u u ≫ (Center.forget C ⋙ Functor.diag C ⋙ T).map (β_ Y Y).hom := by
  have e : pairMap u u = (u ⊗ₘ u) ≫ μ T (Y.1,Y.1) (Y.1,Y.1) := by
    change (𝟙 _ ≫ 𝟙 _) ≫ _ ≫ (μ T _ _ ≫ T.map (𝟙 _)) ≫ T.map (𝟙 _) = _
    erw [T.map_id]
    simp only [Category.id_comp,Category.comp_id]
    rfl
  rw [e,← Category.assoc,eq]
  erw [Category.assoc,Category.assoc,Category.assoc,Functor.Monoidal.δ_μ,Category.comp_id]
  rw [Category.assoc]
  rfl

end CatLib.DiagonalBraid
