/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:14:18 +08:00
-/
module

public import CatLib.FusionCategory.AveragingLocal
public import CatLib.FusionCategory.SubcategoryResolution
public import CatLib.Modular.NormalizedTrace

/-! # Averaging over a fusion subcategory (EGNO 8.20.3)

Averaging the partial traces of a natural family on U ⊗ V gives left
tensoring by an endomorphism of V. The comparison with the double dual
is only natural. In particular the result needs neither a pivotal structure
nor a restriction on the characteristic.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory CatLib.FusionCenter CatLib.Semisimple CatLib.BraidedFusionTrace
namespace CatLib.ClosedSimpleClasses
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
  (S : ClosedSimpleClasses k C) [Fintype (SimpleClass C)] (ψ : 𝟭 C ≅ doubleDual C)
  {V : C} (β : S.property.ι ⋙ tensorRight V ⟶ S.property.ι ⋙ tensorRight V)

omit [IsAlgClosed k] [Fintype (SimpleClass C)] in
private theorem insertRight_id (X D U : C) [ExactPairing X D] [ExactPairing D X]
    (t : X ⊗ V ⟶ X ⊗ V) :
    insertRight X D (𝟙 (U ⊗ D)) t = U ◁ partialTraceLeft (η_ D X) (ε_ X D) t := by
  dsimp only [insertRight, partialTraceLeft]
  rw [id_tensorHom]
  monoidal

/-- The weighted average H_U in (8.74). -/
def partialTraceAverage (U : S.Category) : U.obj ⊗ V ⟶ U.obj ⊗ V :=
  ∑ y : S.Label, rightDim k ψ y.val.rep •
    partialTraceLeft (bidualCup (ψ.app y.val.rep)) (ε_ y.val.rep (y.val.repᘁ))
      ((α_ y.val.rep U.obj V).inv ≫ β.app (S.labelObject y ⊗ U) ≫ (α_ y.val.rep U.obj V).hom)

/-- The operator on V obtained by closing a single simple strand. -/
def averageOnObject : V ⟶ V :=
  ∑ x : S.Label, rightDim k ψ x.val.rep •
    partialTraceLeft (bidualCup (ψ.app x.val.rep)) (ε_ x.val.rep (x.val.repᘁ)) (β.app (S.labelObject x))

/-- Sum (8.75) first over the components of Y ⊗ U and then over those of U ⊗ X*. -/
theorem partialTraceAverage_eq (U : S.Category) :
    S.partialTraceAverage ψ β U = U.obj ◁ S.averageOnObject ψ β := by
  let dim (x : S.Label) := rightDim k ψ x.val.rep
  let PX (x : S.Label) (Z : C) := (simpleSupportProjector k (· = x.val)).app Z
  let PD (y : S.Label) (Z : C) := (simpleSupportProjector k (· = fusionDualClass k y.val)).app Z
  let H (y : S.Label) (p : y.val.rep ⊗ U.obj ⟶ y.val.rep ⊗ U.obj) :=
    @projectedPartial C _ _ y.val.rep (y.val.repᘁ) (reversePairing (ψ.app y.val.rep)) _
      U.obj V p (β.app (S.labelObject y ⊗ U))
  let A (x : S.Label) (p : U.obj ⊗ (x.val.repᘁ : C) ⟶ U.obj ⊗ (x.val.repᘁ : C)) :=
    @insertRight C _ _ x.val.rep (x.val.repᘁ) _ (reversePairing (ψ.app x.val.rep))
      U.obj V p (β.app (S.labelObject x))
  have localFormula (x y : S.Label) :
      dim y • H y (PX x (y.val.rep ⊗ U.obj)) = dim x • A x (PD y (U.obj ⊗ (x.val.repᘁ : C))) := by
    let : ExactPairing (x.val.repᘁ : C) x.val.rep := reversePairing (ψ.app x.val.rep)
    let : ExactPairing (y.val.repᘁ : C) y.val.rep := reversePairing (ψ.app y.val.rep)
    let := simple_rightDual k y.val.rep
    apply averaging_local k x.val (x.val.repᘁ) y.val.rep (y.val.repᘁ) U.obj V
      (β.app (S.labelObject x)) (β.app (S.labelObject y ⊗ U))
    · intro f
      exact β.naturality (ObjectProperty.homMk (X := S.labelObject x) (Y := S.labelObject y ⊗ U) f)
    · exact rightDim_ne_zero k ψ x.val.rep
  have row (y : S.Label) : H y (𝟙 _) = ∑ x : S.Label, H y (PX x _) := by
    let : ExactPairing (y.val.repᘁ : C) y.val.rep := reversePairing (ψ.app y.val.rep)
    have h := S.sum_labelProjector (ObjectProperty.prop_tensor (S.labelObject y).property U.property)
    change (∑ x : S.Label, PX x (y.val.rep ⊗ U.obj)) = 𝟙 (y.val.rep ⊗ U.obj) at h
    change projectedPartial _ _ _ _ = _
    conv_lhs => rw [← h]
    exact projectedPartial_sum _ _
  have col (x : S.Label) : A x (𝟙 _) = ∑ y : S.Label, A x (PD y _) := by
    let : ExactPairing (x.val.repᘁ : C) x.val.rep := reversePairing (ψ.app x.val.rep)
    have h := S.sum_dualLabelProjector (ObjectProperty.prop_tensor U.property (S.rightDual_mem (S.labelObject x).property))
    change (∑ y : S.Label, PD y (U.obj ⊗ (x.val.repᘁ : C))) = 𝟙 (U.obj ⊗ (x.val.repᘁ : C)) at h
    change insertRight _ _ _ _ = _
    conv_lhs => rw [← h]
    exact insertRight_sum _ _
  calc S.partialTraceAverage ψ β U = ∑ y : S.Label, dim y • H y (𝟙 _) := by
         apply Finset.sum_congr rfl
         intro y _
         simp only [H, projectedPartial, id_whiskerRight, Category.id_comp]
         rfl
       _ = ∑ y : S.Label, ∑ x : S.Label, dim y • H y (PX x _) := by
         simp_rw [row, Finset.smul_sum]
       _ = ∑ x : S.Label, ∑ y : S.Label, dim x • A x (PD y _) := by
         simp_rw [localFormula]
         exact Finset.sum_comm
       _ = ∑ x : S.Label, dim x • A x (𝟙 _) := by simp_rw [← Finset.smul_sum, ← col]
       _ = _ := by
         rw [averageOnObject, whiskerLeft_sum]
         apply Finset.sum_congr rfl
         intro x _
         let : ExactPairing (x.val.repᘁ : C) x.val.rep := reversePairing (ψ.app x.val.rep)
         rw [MonoidalLinear.whiskerLeft_smul]
         exact congrArg (dim x • ·) (insertRight_id x.val.rep (x.val.repᘁ) U.obj _)

/-- The printed equality H_U = id_U ⊗ H₁ with both unitors displayed. -/
theorem partialTraceAverage_eq_unit (U : S.Category) :
    S.partialTraceAverage ψ β U =
      U.obj ◁ ((λ_ V).inv ≫ S.partialTraceAverage ψ β (𝟙_ S.Category) ≫ (λ_ V).hom) := by
  rw [partialTraceAverage_eq, partialTraceAverage_eq]
  change _ = U.obj ◁ ((λ_ V).inv ≫ (𝟙_ C) ◁ _ ≫ (λ_ V).hom)
  rw [leftUnitor_naturality, Iso.inv_hom_id_assoc]

end CatLib.ClosedSimpleClasses
