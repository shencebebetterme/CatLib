/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:18:22 +08:00
-/
module

public import CatLib.FusionCategory.SubcategoryAveraging
public import CatLib.TensorCategory.Pivotal.PartialTraceMonodromy
public import CatLib.Modular.NormalizedLoops

/-! # The weighted column sum and the centralizer (EGNO 8.77)

The averaged monodromy is a scalar on a simple open strand. Applying
the averaging lemma before and after expanding the two hexagons shows
that this scalar kills the difference between monodromy and identity.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory BraidedCategory CatLib.FusionCenter CatLib.BraidedFusionTrace
open scoped Classical
namespace CatLib.ClosedSimpleClasses
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C] [BraidedCategory C]
  (S : ClosedSimpleClasses k C) [Fintype (SimpleClass C)] (ψ : 𝟭 C ≅ doubleDual C)

/-- The column sum in Proposition 8.20.5. -/
def weightedColumn (V : C) : k :=
  ∑ y : S.Label, squaredNormOfIso k (ψ.app y.val.rep) * normalizedS k ψ y.val.rep V

/-- Monodromy on U ⊗ V, natural in the subcategory object U. -/
def monodromyFamily (V : C) : S.property.ι ⋙ tensorRight V ⟶ S.property.ι ⋙ tensorRight V where
  app U := (doubleBraiding U.obj V).hom
  naturality U W f := by
    change f.hom ▷ V ≫ _ = _ ≫ f.hom ▷ V
    simp [doubleBraiding, braiding_naturality_left_assoc, braiding_naturality_right]

omit [IsAlgClosed k] [BraidedCategory C] [Fintype (SimpleClass C)] in
private theorem weight_eq (Y : C) :
    squaredNormOfIso k (ψ.app Y) = rightDim k ψ Y * leftDim k ψ Y :=
  squaredNormOfIso_eq k (ψ.app Y)

/-- Closing the two crossings around the simple strand gives the scalar weighted sum. -/
theorem averageOnObject_monodromy (V : C) [Simple V] :
    S.averageOnObject ψ (S.monodromyFamily V) = S.weightedColumn ψ V • 𝟙 V := by
  rw [averageOnObject, weightedColumn, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro y _
  change rightDim k ψ y.val.rep • (negativeLoop k ψ y.val.rep).app V = _
  rw [negativeLoop_simple, weight_eq, smul_smul, mul_assoc]

/-- Equation (8.77), including in characteristics in which dim(S) vanishes. -/
theorem weightedColumn_smul_monodromy (U : S.Category) (V : C) [Simple V] :
    S.weightedColumn ψ V • (doubleBraiding U.obj V).hom =
      S.weightedColumn ψ V • 𝟙 (U.obj ⊗ V) := by
  have h := S.partialTraceAverage_eq ψ (S.monodromyFamily V) U
  rw [averageOnObject_monodromy, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id] at h
  refine Eq.trans ?_ h
  rw [partialTraceAverage, weightedColumn, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro y _
  change _ = rightDim k ψ y.val.rep • partialTraceLeft _ _
    ((α_ y.val.rep U.obj V).inv ≫ (doubleBraiding (y.val.rep ⊗ U.obj) V).hom ≫ (α_ _ _ _).hom)
  rw [partialTraceLeft_monodromy_tensor]
  change _ = rightDim k ψ y.val.rep • ((β_ U.obj V).hom ≫
    (negativeLoop k ψ y.val.rep).app V ▷ U.obj ≫ (β_ V U.obj).hom)
  rw [negativeLoop_simple, MonoidalLinear.smul_whiskerRight]
  change _ = rightDim k ψ y.val.rep • ((β_ U.obj V).hom ≫
    ((leftDim k ψ y.val.rep * normalizedS k ψ y.val.rep V) • (𝟙 V ▷ U.obj)) ≫ (β_ V U.obj).hom)
  rw [id_whiskerRight V U.obj, Linear.smul_comp, Category.id_comp, Linear.comp_smul,
    smul_smul, weight_eq, mul_assoc]
  rfl

/-- Outside the centralizer the weighted column vanishes, in every characteristic. -/
theorem weightedColumn_eq_zero_of_not_centralizes {V : C} [Simple V]
    (hV : ¬ ∀ U : S.Category, Centralizes U.obj V) : S.weightedColumn ψ V = 0 := by
  by_contra h
  apply hV
  intro U
  exact (smul_right_injective _ h) (S.weightedColumn_smul_monodromy ψ U V)

end CatLib.ClosedSimpleClasses
