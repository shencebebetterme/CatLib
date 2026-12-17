/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 06:15:24 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.InvertibleSubcategory
public import CatLib.FusionCategory.Dimension.Dominant
public import CatLib.TensorCategory.Classification

/-! # Pointed subcategories and quotients in EGNO 9.7.9

In a fusion quotient the tensor unit stays simple. Images of invertible
objects are then simple, so dominance forces every simple in the quotient
to be invertible. This is the single-component case of the pointed-quotient
argument used in EGNO's proof.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] [IsAlgClosed k]
    {C D : Type*} [Category* C] [Category* D] [FusionCategory k C]

/-- Every fusion subcategory of a pointed fusion category is pointed. -/
theorem ClosedSimpleClasses.pointed_of_pointed [Fintype (SimpleClass C)]
    (S : ClosedSimpleClasses k C) (h : IsPointedTensorCategory (C := C)) :
    IsPointedTensorCategory (C := S.Category) := by
  let := SimpleClass.fintype k S.Category
  intro X _
  let a := SimpleClass.of X
  let i := S.simpleEquiv a
  have dim : fusionFPDim k a.rep = 1 := by
    rw [S.fpDim_obj, ← fusionFPDim_iso k (S.underlyingRepIso a)]
    exact fusionFPDim_rep_of_invertible k i.val (h _ inferInstance)
  exact (tensorInvertible_of_fusionFPDim_sq k a (by rw [dim, one_pow])).of_iso (SimpleClass.repOfIso X)

variable [FusionCategory k D]

/-- A dominant additive tensor functor out of a pointed fusion category
has pointed fusion target. -/
theorem pointed_of_dominant (F : C ⥤ D) [F.Additive] [F.Monoidal] (dom : IsDominant F)
    (pt : IsPointedTensorCategory (C := C)) : IsPointedTensorCategory (C := D) := by
  let := SimpleClass.fintype k D
  let S := ClosedSimpleClasses.invertibles k D
  have hS := S.isTensor
  have image (X : C) : S.property (F.obj X) := by
    obtain ⟨n,v,⟨e⟩⟩ := (IsMultifusionCategory.semisimple (k := k) X).exists_rep_decomposition
    let q := F.mapIso e ≪≫ F.mapBiproduct (fun i => (v i).rep)
    apply hS.of_iso q.symm
    apply hS.sum
    intro i
    rw [ClosedSimpleClasses.invertibles_property]
    intro T _ _ contains
    exact contains _ ((pt _ inferInstance).map F)
  intro Y _
  let j := SimpleClass.of Y
  obtain ⟨X, W, f, g, hf, hg⟩ := dom j.rep
  have hj := (S.simple_rep j).mp (hS.subquotient ⟨W,f,g,hf,hg⟩ (image X))
  exact IsTensorInvertible.of_iso hj (SimpleClass.repOfIso Y)

/-- In particular, a fusion quotient of a pointed category is group-theoretical. -/
theorem groupTheoretical_of_dominant_pointed (F : C ⥤ D) [F.Additive] [F.Monoidal]
    (dom : IsDominant F) (pt : IsPointedTensorCategory (C := C)) :
    IsGroupTheoreticalFusion k D :=
  groupTheoretical_of_pointed k D (pointed_of_dominant k F dom pt)

end CatLib
