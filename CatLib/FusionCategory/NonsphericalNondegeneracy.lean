/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:43:03 +08:00
-/
module

public import CatLib.FusionCategory.RestrictedSMatrix

/-! # Invertibility of the normalized S-matrix and the Müger center -/

@[expose] public section
noncomputable section
open CategoryTheory Limits MonoidalCategory CatLib.BraidedFusionTrace
open scoped Classical MonoidalLeftAction
namespace CatLib
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [BraidedFusionCategory k C]
variable [Fintype (SimpleClass C)] (ψ : 𝟭 C ≅ doubleDual C)
local notation "T" => (⊤ : ClosedSimpleClasses k C)
open ClosedSimpleClasses

/-- The normalized mixed-trace matrix of Definition 8.19.2. -/
def BraidedFusionTrace.normalizedSMatrix : Matrix (SimpleClass C) (SimpleClass C) k :=
  Matrix.of fun i j => normalizedS k ψ i.rep j.rep

/-- A transparent simple has the same column as the unit. Thus nonsingularity forces
the transparent subcategory to consist of sums of units, in any characteristic. -/
theorem muger_of_normalizedSMatrix_isUnit (h : IsUnit (normalizedSMatrix ψ)) : IsMugerNondegenerate C := by
  rw [isMugerNondegenerate_iff_centralizer_top k]
  apply le_antisymm _ (ClosedSimpleClasses.trivial_le _)
  intro i hi
  change i = fusionUnitClass k
  apply (Matrix.linearIndependent_col_iff_isUnit.mpr h).injective
  funext x
  change normalizedS k ψ x.rep i.rep = normalizedS k ψ x.rep (fusionUnitClass k).rep
  rw [normalizedS_eq_one_of_centralizes ψ _ _ ((hi x.rep (fun _ _ => True.intro)).symm),
    normalizedS_eq_one_of_centralizes ψ _ _ (((T).centralizer.unit x.rep (fun _ _ => True.intro)).symm)]

omit [IsAlgClosed k] [Fintype (SimpleClass C)] in
/-- Tensoring a sum of units with a simple cannot produce a different simple quotient. -/
theorem simple_eq_of_epi_sumOfUnits_tensor {W : C} (hw : IsSumOfTensorUnits W)
    {y z : SimpleClass C} (f : W ⊗ z.rep ⟶ y.rep) [Epi f] : y = z := by
  obtain ⟨n, ⟨e⟩⟩ := hw
  let F := tensorRight z.rep
  let a : W ⊗ z.rep ≅ ⨁ fun _ : Fin n => z.rep :=
    F.mapIso e ≪≫ F.mapBiproduct _ ≪≫ biproduct.mapIso (fun _ => λ_ z.rep)
  by_contra ne
  have zero : a.inv ≫ f = 0 := by
    apply biproduct.hom_ext'
    intro j
    rw [comp_zero]
    by_contra nz
    exact ne (SimpleClass.eq_of_nonzero_to_iso_rep (Iso.refl _) _ nz).symm
  exact id_nonzero y.rep ((cancel_epi (a.inv ≫ f)).mp (by rw [zero, zero_comp, zero_comp]))

/-- For a trivial Müger center, the Chapter 7 component of each simple is a singleton. -/
theorem component_eq_iff_of_muger (nd : IsMugerNondegenerate C) (y z : SimpleClass C) :
    (T).centralizerComponent y = (T).centralizerComponent z ↔ y = z := by
  refine ⟨fun he => ?_, congrArg _⟩
  obtain ⟨W, f, hf⟩ := ((T).component_eq_iff y z).mp he
  have hw : (T).centralizer.property W.obj := W.property
  rw [(isMugerNondegenerate_iff_centralizer_top k).mp nd] at hw
  exact simple_eq_of_epi_sumOfUnits_tensor ((ClosedSimpleClasses.trivial_property _).mp hw) f

/-- EGNO 8.20.7, last assertion, for an arbitrary braided fusion category in characteristic zero. -/
theorem normalizedSMatrix_isUnit_iff_muger [CharZero k] :
    IsUnit (normalizedSMatrix ψ) ↔ IsMugerNondegenerate C := by
  refine ⟨muger_of_normalizedSMatrix_isUnit ψ, fun nd => Matrix.linearIndependent_col_iff_isUnit.mp ?_⟩
  let A := (T).restrictedSMatrix ψ
  have orth (i j : SimpleClass C) : (T).columnForm ψ (A.col i) (A.col j) = 0 ↔ i ≠ j := by
    rw [(T).columnForm_eq_zero_iff, ne_eq, component_eq_iff_of_muger nd]
  have li : LinearIndependent k A.col := LinearMap.BilinForm.linearIndependent_of_iIsOrtho
    (fun i j h => (orth i j).mpr h) (fun i h => (orth i i).mp h rfl)
  let restrict : (SimpleClass C → k) →ₗ[k] ((T).Label → k) :=
    LinearMap.pi fun i => LinearMap.proj i.val
  exact LinearIndependent.of_comp restrict li

end CatLib
