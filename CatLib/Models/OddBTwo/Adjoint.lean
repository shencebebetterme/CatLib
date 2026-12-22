/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 22:13:42 +08:00
-/
module

public import CatLib.Models.OddBTwo.Model
public import CatLib.FusionCategory.Grading.DisjointAdjoint
public import CatLib.FusionCategory.Grading.CentralSeries

/-! # The root-lattice sector is exactly the adjoint subcategory -/

@[expose] public section
noncomputable section
namespace CatLib.OddBTwo
open SmallGlobal.Cubic
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {z : ℂ}
open SmallGlobal
open scoped Classical
variable {C D : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C]
    [Category.{0} D] [BraidedFusionCategory ℂ D]
    {r : RibbonStructure C} {r' : RibbonStructure D}
open TensorLink ClosedSimpleClasses
attribute [local instance] Abelian.hasFiniteBiproducts
variable [Fintype (SimpleClass C)] [Fintype (SimpleClass D)]

omit [Fintype (SimpleClass C)] in
/-- The adjoint subcategory contains the square of a self-dual simple.
When the fourth power covers all simples it is the whole category. -/
theorem perfect_of_four {X : C} [Simple X] (sd : X ≅ Xᘁ) (h : Covers (tower X 4)) :
    ∀ A : C, adjointSubcategory ⊤ A := by
  let P := adjointSubcategory (⊤ : ObjectProperty C)
  have S : IsTensorSubcategory P := tensorSerreClosure_isTensor _
  have square : P (X ⊗ X) :=
    fun _ _ _ gen => gen _ ⟨X,trivial,inferInstance,⟨whiskerLeftIso X sd⟩⟩
  have full : P (tower X 4) := by
    let e : tower X 4 ≅ (X ⊗ X) ⊗ (X ⊗ X) :=
      whiskerRightIso (whiskerRightIso (whiskerRightIso (λ_ X) X) X) X ≪≫ α_ _ _ _
    exact S.of_iso e.symm (S.tensor square square)
  intro A
  obtain ⟨n,V,s,⟨e⟩⟩ := IsMultifusionCategory.semisimple (k:=ℂ) A
  apply S.of_iso e.symm
  apply S.sum
  intro i
  let := s i
  obtain ⟨v⟩ := h (SimpleClass.of (V i))
  let : Mono v.i := mono_of_mono_fac v.retract
  exact S.of_iso (SimpleClass.repOfIso (V i)) (S.of_mono v.i full)

theorem Model.perfect (M : Model r z) :
    ∀ A : C, adjointSubcategory ⊤ A := by
  obtain ⟨T⟩ := table_of_nine M.global_dim M.nonpointed
  exact perfect_of_four T.selfDual.some T.covers

/-- For any realization inside a graded ambient category, identifying
the integral weights with degree one already identifies the adjoint
subcategory, independently of the tensor products of the spinors. -/
theorem Model.adjoint (M : Model r z) (j : LinearBraidedEmbedding ℂ C D)
    {G : Type} [Group G] (γ : FusionGrading ℂ D G)
    (root : j.F.essImage = γ.component ℂ D 1) :
    j.F.essImage = adjointSubcategory ⊤ := by
  refine le_antisymm ?_ ((γ.adjoint_le_neutral ℂ D).trans root.ge)
  let I := FusionImage.classes ℂ j.F j.ff
  have eq : I.property = j.F.essImage := funext fun X => propext (FusionImage.property ℂ j.F j.ff X)
  rw [← eq]
  unfold I
  rw [← image_perfect j M.perfect,property_adjoint]
  exact adjointSubcategory_mono le_top

/-- A reference model at the chosen primitive root can be obtained from
the input in the nonpointed branch. The equivalence applies equally to
any independent realization of the alcove presentation. -/
theorem yu (h : (∑ i, ribbonSimpleDimension r i ^ 2) = 9) (hz : IsPrimitiveRoot z 18) :
    IsPointedTensorCategory (C:=C) ∨
    (∃ τ : ℂ ≃ₐ[ℚ] ℂ, letI := conjugate C τ.toRingEquiv; Nonempty (Model r z)) ∧
    (∀ D : Type 1, ∀ [Category.{0} D] [BraidedFusionCategory ℂ D] [Fintype (SimpleClass D)],
      ∀ r' : RibbonStructure D, Model r' z →
      ∃ σ : ℂ ≃ₐ[ℚ] ℂ, letI := conjugate D σ.toRingEquiv; Nonempty (LinearBraidedEquivalence ℂ C D)) := by
  by_cases pt : IsPointedTensorCategory (C:=C)
  · exact .inl pt
  exact .inr ⟨realize h pt hz,fun _ _ _ _ _ M => (classification h M).resolve_left pt⟩

end CatLib.OddBTwo
