/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 21:48:32 +08:00
-/
module

public import CatLib.FusionCategory.Braid.CenterDescent
public import CatLib.FusionCategory.Frobenius.DiagonalGrading
public import CatLib.FusionCategory.Frobenius.GradedProduct
public import CatLib.FusionCategory.Pointed.BraidImage

/-! # Finite braid image descent from fiber squares -/

@[expose] public section
noncomputable section
namespace CatLib.DiagonalBraid
open CategoryTheory MonoidalCategory DeligneTensorProduct
open scoped Classical TensorProduct CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false

open ArtinBraid Frobenius
attribute [local instance] fusionProductCategory ClosedSimpleClasses.fusionCategory
set_option maxHeartbeats 1200000
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {C : Type (u+1)}
  [Category.{u} C] [FusionCategory k C] [Fintype (SimpleClass C)]
  [Fintype (SimpleClass (FusionProduct k C C))]
  {G : Type*} [Group G] (γ : FusionGrading k C G)
local notation "S" => diagonalClasses (productGrading γ γ)

/-- The fusion subcategory of pairs with equal degrees. -/
abbrev fiberSquare := (S).Category

/-- Pure exterior objects identify the representatives used in the
product grading. -/
def exteriorRep (k : Type u) [Field k] [IsAlgClosed k]
    {C D : Type (u+1)} [Category.{u} C] [Category.{u} D] [FusionCategory k C] [FusionCategory k D]
    (i : SimpleClass C) (j : SimpleClass D) :
    (pairClasses k C D (i,j)).rep ≅ (ofFusion k C D).tensor.obj.obj (i.rep,j.rep) :=
  pairClassesRepIso k C D i j ≪≫
    Functor.Monoidal.μIso (purePairs k C D) (i.rep, 𝟙_ D) (𝟙_ C, j.rep) ≪≫
    (purePairs k C D).mapIso ((ρ_ i.rep).prod (λ_ j.rep)) ≪≫
    (ofFusionExteriorIso k C D).symm.app (i.rep,j.rep)

theorem square_of_equal (i j : SimpleClass C) (h : γ.degree i = γ.degree j) :
    (S).property ((ofFusion k C C).tensor.obj.obj (i.rep,j.rep)) := by
  apply (S).property.prop_of_iso (exteriorRep k i j)
  apply ((S).simple_rep _).mpr
  let a := pairClasses k C C
  change γ.degree (a.symm (a (i,j))).1 = γ.degree (a.symm (a (i,j))).2
  rw [Equiv.symm_apply_apply]; exact h

/-- Finiteness descends from the center of the fiber square to the
original center. No assumption is made on the support of the grading. -/
theorem fiber_descent (fin : PropertyF (Center (fiberSquare γ))) : PropertyF (Center C) :=
  center_descent (ofFusion k C C) (S) (fun i => square_of_equal γ i i rfl) fin

theorem fiber_groupTheoretical (gt : IsGroupTheoreticalFusion k (fiberSquare γ)) :
    PropertyF (Center C) :=
  fiber_descent γ gt.center_propertyF

end CatLib.DiagonalBraid
