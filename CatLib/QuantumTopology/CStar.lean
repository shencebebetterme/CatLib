/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 19:23:10 +08:00
-/
module

public import CatLib.CategoryTheory.Dagger
public import Canon.TensorCat.Unitary.CStarTensor
public import Canon.Lemmas.TensorCat.Unitary
import Mathlib.Analysis.Normed.Module.Seminorm.Norm

/-! # Norms and positive daggers

The C*-axioms phrased using existence of complete seminorms are equivalent
to the bundled Banach data with a specified dagger. This comparison needs
neither rigidity nor finite-dimensional homs.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumTopology
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
variable (C : Type*) [Category* C] [Preadditive C] [Linear ℂ C]

section FromCatLib
variable [CStarCategory C]

/-- The same dagger, now bundled as a conjugate-linear map. -/
@[instance_reducible] def tensorDagger : TensorCat.DaggerCategory C where
  dagger := {
    toFun := dagger
    map_add' := CStarCategory.dagger_add
    map_smul' := CStarCategory.dagger_smul }
  dagger_comp := DaggerCategory.dagger_comp
  dagger_dagger := DaggerCategory.dagger_dagger

/-- The actual Banach norms of the input category witness the C*-axioms. -/
theorem isCStar : letI := tensorDagger C
    TensorCat.IsCStarCategory C := by
  let := tensorDagger C
  let N (X Y : C) : Seminorm ℂ (X ⟶ Y) := by
    let := CStarCategory.homNormedAddCommGroup X Y
    let := CStarCategory.homNormedSpace X Y
    exact normSeminorm ℂ _
  refine ⟨fun ⦃_ _⦄ f => CStarCategory.comp_dagger_positive f, N, ?_, ?_,
    fun _ _ _ f g => CStarCategory.norm_comp_le f g,
    fun _ _ f => CStarCategory.norm_comp_dagger f⟩
  · intro X Y f
    let := CStarCategory.homNormedAddCommGroup X Y
    change ‖f‖ = 0 → f = 0
    exact norm_eq_zero.mp
  · intro X Y u hu
    let := CStarCategory.homNormedAddCommGroup X Y
    let := CStarCategory.complete X Y
    have hc : CauchySeq u := by
      rw [Metric.cauchySeq_iff]
      simp only [dist_eq_norm]
      exact hu
    obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hc
    exact ⟨x,tendsto_iff_norm_sub_tendsto_zero.mp hx⟩

end FromCatLib

section ToCatLib
variable [TensorCat.DaggerCategory C]

/-- Forget the linear structure of a dagger. -/
@[instance_reducible] def underlyingDagger : DaggerCategory C where
  dagger := TensorCat.DaggerCategory.dagger
  dagger_id := TensorCat.DaggerCategory.dagger_id
  dagger_comp := TensorCat.DaggerCategory.dagger_comp
  dagger_dagger := TensorCat.DaggerCategory.dagger_dagger

/-- Recover the Banach structure with exactly the given dagger. -/
theorem cstar_of_norm [TensorCat.IsCStarCategory C] :
    ∃ c : CStarCategory C, c.toDaggerCategory = underlyingDagger C := by
  obtain ⟨N,sep,complete,comp,sq⟩ := TensorCat.IsCStarCategory.exists_cstarNorm (C := C)
  let n (X Y : C) : Norm (X ⟶ Y) := ⟨N X Y⟩
  let core (X Y : C) : letI := n X Y; NormedSpace.Core ℂ (X ⟶ Y) := by
    let := n X Y
    exact {
      norm_nonneg f := apply_nonneg (N X Y) f
      norm_smul r f := (N X Y).smul' r f
      norm_triangle f g := map_add_le_add (N X Y) f g
      norm_eq_zero_iff f := ⟨sep X Y f, fun h => h ▸ map_zero (N X Y)⟩ }
  refine ⟨{
    toDaggerCategory := underlyingDagger C
    dagger_add := fun _ _ => map_add TensorCat.DaggerCategory.dagger _ _
    dagger_smul := fun _ _ => map_smulₛₗ TensorCat.DaggerCategory.dagger _ _
    homNorm := n
    normCore := core
    complete := fun X Y => ?_
    norm_comp_le := comp _ _ _
    norm_comp_dagger := sq _ _
    comp_dagger_positive := fun f => TensorCat.IsCStarCategory.cstarPositive f }, rfl⟩
  let := n X Y
  let := NormedAddCommGroup.ofCore (core X Y)
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  rw [Metric.cauchySeq_iff] at hu
  simp only [dist_eq_norm] at hu
  obtain ⟨x,hx⟩ := complete X Y u hu
  exact ⟨x,tendsto_iff_norm_sub_tendsto_zero.mpr hx⟩

end ToCatLib
end CatLib.QuantumTopology
