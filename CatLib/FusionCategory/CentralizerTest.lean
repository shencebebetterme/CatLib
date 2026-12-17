/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:22:25 +08:00
-/
module

public import CatLib.FusionCategory.CentralizerAveraging
public import CatLib.FusionCategory.Dimension.TotalPositivity
public import CatLib.NumberTheory.TotalPositivitySum

/-! # Detecting the centralizer by normalized columns (EGNO 8.20.5) -/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory CatLib.FusionCenter CatLib.BraidedFusionTrace Module
open scoped Classical MonoidalCategory
namespace CatLib.ClosedSimpleClasses
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
  [BraidedCategory C] (S : ClosedSimpleClasses k C) [Fintype (SimpleClass C)] (ψ : 𝟭 C ≅ doubleDual C)

omit [Fintype (SimpleClass C)] in
theorem normalizedS_eq_one_of_centralizes (Y V : C) [Simple Y] [Simple V] (h : Centralizes Y V) :
    normalizedS k ψ Y V = 1 := by
  have loop := negativeLoop_simple k ψ Y V
  change partialTraceLeft (bidualCup (ψ.app Y)) (ε_ Y (Yᘁ))
    (doubleBraiding Y V).hom = _ at loop
  rw [h] at loop
  have cup : bidualCup (ψ.app Y) ≫ ε_ Y (Yᘁ) = leftDim k ψ Y • 𝟙 _ := by
    change (η_ (Yᘁ : C) ((Yᘁ : C)ᘁ) ≫ (Yᘁ : C) ◁ (ψ.app Y).inv) ≫ ε_ Y (Yᘁ) = _
    rw [Category.assoc]
    have e := rightAdjointMate_comp_evaluation (X := ((Yᘁ : C)ᘁ : C)) (Y := Y) (ψ.app Y).inv
    exact (congrArg (η_ (Yᘁ : C) ((Yᘁ : C)ᘁ) ≫ ·) e.symm).trans (quantumDimension_asHom k _)
  have cl : partialTraceLeft (bidualCup (ψ.app Y)) (ε_ Y (Yᘁ)) (𝟙 (Y ⊗ V)) =
      (λ_ V).inv ≫ (bidualCup (ψ.app Y) ≫ ε_ Y (Yᘁ)) ▷ V ≫ (λ_ V).hom := by
    dsimp only [partialTraceLeft]; monoidal
  rw [cl, cup, MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp,
    Category.id_comp, Linear.comp_smul, Iso.inv_hom_id] at loop
  have eq := smul_left_injective k (id_nonzero V) loop
  exact (mul_left_cancel₀ (leftDim_ne_zero k ψ Y) (by simpa using eq.symm : leftDim k ψ Y *
    normalizedS k ψ Y V = leftDim k ψ Y * 1))

omit [BraidedCategory C] in
theorem sum_squaredNorm_label_ne_zero [CharZero k] :
    ∑ y : S.Label, squaredNormOfIso k (ψ.app y.val.rep) ≠ 0 := by
  let : Nonempty S.Label := ⟨⟨fusionUnitClass k,S.unit⟩⟩
  exact (IsTotallyPositiveAlgebraic.sum fun y : S.Label =>
    (squaredNormOfIso_totallyPositive k (fun i => ψ.app i.rep) y.val).1).ne_zero

/-- In characteristic zero the weighted column vanishes exactly outside the centralizer. -/
theorem weightedColumn_eq_zero_iff [CharZero k] (V : C) [Simple V] :
    S.weightedColumn ψ V = 0 ↔ ¬ ∀ U : S.Category, Centralizes U.obj V := by
  refine ⟨fun z h => S.sum_squaredNorm_label_ne_zero ψ ?_, S.weightedColumn_eq_zero_of_not_centralizes ψ⟩
  have eq (y : S.Label) := normalizedS_eq_one_of_centralizes ψ y.val.rep V (h (S.labelObject y))
  simpa only [weightedColumn, eq, mul_one] using z

/-- A simple centralizes S precisely when its normalized S-column restricts to one on S. -/
theorem centralizes_iff_normalizedS_eq_one [CharZero k] (V : C) [Simple V] :
    (∀ U : S.Category, Centralizes U.obj V) ↔ ∀ y : S.Label, normalizedS k ψ y.val.rep V = 1 := by
  refine ⟨fun h y => normalizedS_eq_one_of_centralizes ψ _ _ (h (S.labelObject y)), fun h => ?_⟩
  by_contra hc
  have z := S.weightedColumn_eq_zero_of_not_centralizes ψ hc
  apply S.sum_squaredNorm_label_ne_zero ψ
  simpa only [weightedColumn, h, mul_one] using z

end CatLib.ClosedSimpleClasses
