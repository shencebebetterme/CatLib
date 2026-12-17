/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:38:53 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Centralizer.ScalarMonodromy
public import CatLib.FusionCategory.TensorClosedSimples
public import CatLib.TensorCategory.Braided.Fusion
public import CatLib.Modular.NormalizedPlanar
public import CatLib.TensorCategory.ChevalleyCriterion

/-! # Projective centralization and adjoint products (EGNO 8.22.1 and 8.22.5) -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory BraidedCategory FusionCenter BraidedFusionTrace
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [BraidedFusionCategory k C]

/-- Closing the last strand along a splitting of the unit detects scalar monodromy
on the other two. The open strand need only have scalar endomorphisms. -/
theorem hasScalarDoubleBraiding_of_centralizes_tensor {X Y D E : C} [Simple X]
    (p : Retract (𝟙_ C) (D ⊗ E)) (h : Centralizes X (Y ⊗ D)) : HasScalarDoubleBraiding k X Y := by
  have loop := partialTraceRight_monodromy X Y D p.i p.r
  rw [h, Category.id_comp, Iso.hom_inv_id] at loop
  have close : partialTraceRight p.i p.r (𝟙 ((X ⊗ Y) ⊗ D)) = 𝟙 _ := by
    calc
      _ = (ρ_ (X ⊗ Y)).inv ≫ (X ⊗ Y) ◁ (p.i ≫ p.r) ≫ (ρ_ (X ⊗ Y)).hom := by
        dsimp only [partialTraceRight]
        rw [whiskerLeft_comp]
        monoidal
      _ = _ := by simp
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k (partialTraceRight p.i p.r (doubleBraiding X D).hom)
  rw [close, ← hc, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, Linear.smul_comp,
    Category.id_comp, Linear.comp_smul] at loop
  change 𝟙 (X ⊗ Y) = c • (doubleBraiding X Y).hom at loop
  by_cases zero : c = 0
  · have z := (IsZero.iff_id_eq_zero _).mpr (by simpa [zero] using loop)
    exact ⟨1, z.eq_of_src _ _⟩
  · refine ⟨(Units.mk0 c zero)⁻¹, ?_⟩
    simpa [smul_smul, zero] using congrArg (c⁻¹ • ·) loop.symm

/-- A split simple object and its right dual detect projective centralization. -/
theorem hasScalarDoubleBraiding_iff_centralizes_tensor_dual (X Y : C) [Simple X] [Simple Y] :
    HasScalarDoubleBraiding k X Y ↔ Centralizes X (Y ⊗ (Yᘁ : C)) := by
  constructor
  · rintro ⟨r, hr⟩
    have h : ScalarMonodromy r X Y := hr
    exact (ScalarMonodromy.one_iff (k := k)).mp (by simpa using h.tensor_right h.dual_right)
  · intro h
    let D := (Yᘁ : C)
    let : Simple D := simple_rightDual_of_simple k Y
    let := RingCategory.simpleUnit (C := C) k
    let := FusionCategory.projective k (𝟙_ C)
    let := injective_of_projective (𝟙_ C)
    let i := η_ D (Dᘁ : C)
    let : Mono i := (coevaluation_mono_evaluation_epi D (Dᘁ : C) (id_nonzero D)).1
    exact hasScalarDoubleBraiding_of_centralizes_tensor
      (⟨i, Injective.factorThru (𝟙 _) i, Injective.comp_factorThru ..⟩ : Retract (𝟙_ C) (D ⊗ (Dᘁ : C))) h

omit [IsAlgClosed k] in
/-- Projective centralization is symmetric, including for nonsimple objects. -/
theorem ProjectivelyCentralizes.symm {X Y : C} (h : ProjectivelyCentralizes k X Y) :
    ProjectivelyCentralizes k Y X := by
  intro T S _ _ j i hj hi
  obtain ⟨r, eq⟩ := h S T i j hi hj
  exact ⟨r, (ScalarMonodromy.symm eq : ScalarMonodromy r T S)⟩

omit [IsAlgClosed k] in
/-- On simple objects the constituentwise condition is precisely scalar monodromy. -/
theorem projectivelyCentralizes_simple_iff (X Y : C) [Simple X] [Simple Y] :
    ProjectivelyCentralizes k X Y ↔ HasScalarDoubleBraiding k X Y := by
  constructor
  · intro h
    exact h X Y (𝟙 _) (𝟙 _) inferInstance inferInstance
  · rintro ⟨r,hr⟩ S T _ _ i j hi hj
    let h : ScalarMonodromy r X Y := hr
    let := (tensorLeftAdjunction X (Xᘁ : C)).isRightAdjoint
    let := (tensorLeftAdjunction T (Tᘁ : C)).isRightAdjoint
    let : Mono (X ◁ j) := (tensorLeft X).map_mono j
    let : Mono (T ◁ i) := (tensorLeft T).map_mono i
    exact ⟨r, ((h.of_mono_right j).symm.of_mono_right i).symm⟩

/-- EGNO 8.22.5, all three criteria for a pair of simple objects. -/
theorem projectivelyCentralizes_iff_centralizes_adjoint (X Y : C) [Simple X] [Simple Y] :
    (ProjectivelyCentralizes k X Y ↔ Centralizes X (Y ⊗ (Yᘁ : C))) ∧
    (ProjectivelyCentralizes k X Y ↔ Centralizes (X ⊗ (Xᘁ : C)) Y) := by
  have test (A B : C) [Simple A] [Simple B] := (projectivelyCentralizes_simple_iff (k := k) A B).trans
    (hasScalarDoubleBraiding_iff_centralizes_tensor_dual A B)
  exact ⟨test X Y, (Iff.intro ProjectivelyCentralizes.symm ProjectivelyCentralizes.symm).trans
    ((test Y X).trans ⟨Centralizes.symm, Centralizes.symm⟩)⟩

end CatLib

