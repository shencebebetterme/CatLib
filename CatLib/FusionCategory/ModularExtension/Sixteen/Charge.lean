/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:55:38 +08:00
-/
module

public import CatLib.FusionCategory.ModularExtension.Minimal.ByCharge
public import CatLib.FusionCategory.ModularExtension.Sixteen.TraceFormula

/-!
# Central charge from the odd sector

The tensor square of an odd simple has support on the tensor unit and the
fermion. Their combined multiplicity computes the squared dimension
of the odd object. For an odd simple object the sum of the two crossing
traces recovers its twist times its ribbon dimension.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorCategory.Sixteen
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {M : Type*} [Category* M] [BraidedFusionCategory ℂ M]
    {ι : SVec ℂ ⥤ M} [ι.Braided] (hι : IsMinimalExtension ι)
    {r : RibbonStructure M} (hr : PositiveRibbon r) {ψ : SimpleClass M}
    (e : ψ.rep ≅ ι.obj (SVec.oddLine ℂ))
local notation "u" => fusionUnitClass (C := M) ℂ
local notation "d" => ribbonSimpleDimension r
local notation "t" => FusionCenter.twistScalar ℂ r

include e in
theorem fermion_fpDim : fusionFPDim ℂ ψ.rep = 1 := by
  obtain ⟨a⟩ := nonempty_map_fermion_tensor_iso_unit ι
  have h := fusionFPDim_iso ℂ ((e ⊗ᵢ e) ≪≫ a)
  rw [fusionFPDim_tensor,fusionFPDim_unit] at h
  nlinarith [fusionFPDim_rep_pos ℂ ψ]

include hι hr e in
theorem fermion_twist : t ψ = -1 := by
  exact twistScalar_of_iso r ψ e (hι.fermion_dimension_twist hr).2

include hι e in
theorem odd_of_ne {i : SimpleClass M} (hu : i ≠ u) (hf : i ≠ ψ) : IsOdd ι i.rep := by
  let := hι.isFusion
  obtain ⟨a⟩ := nonempty_map_fermion_tensor_iso_unit ι
  apply (isOdd_iff_anticentralize _).mpr
  apply (centralize_or_anticentralize a i.rep).resolve_left
  intro h
  rcases hι.nonempty_iso_of_centralize_fermion (inferInstance : Simple i.rep) h.symm
    with b | b
  · exact hu (SimpleClass.eq_of_iso (b.some ≪≫ (fusionUnitClassRepIso ℂ).symm))
  · exact hf (SimpleClass.eq_of_iso (b.some ≪≫ e.symm))

include hι e in
theorem unit_ne_fermion : u ≠ ψ := by
  intro h
  exact hι.isEmpty_fermion_iso_unit.false
    (e.symm ≪≫ eqToIso (congrArg SimpleClass.rep h.symm) ≪≫ fusionUnitClassRepIso ℂ)

variable [Fintype (SimpleClass M)]

include hι e in
private theorem sum_even {K : Type*} [AddCommMonoid K] (f : SimpleClass M → K)
    (zero : ∀ i, IsOdd ι i.rep → f i = 0) : ∑ i, f i = f u + f ψ := by
  have ne := unit_ne_fermion hι e
  rw [← Finset.sum_pair ne]
  apply (Finset.sum_subset (Finset.subset_univ _ ) _).symm
  intro i _ hi
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi
  exact zero i (odd_of_ne hι e hi.1 hi.2)

omit [Fintype (SimpleClass M)] in
include hι in
theorem odd_channel_zero {X Y : M} (hX : IsOdd ι X) (hY : IsOdd ι Y) :
    Module.finrank ℂ (Y ⟶ X ⊗ X) = 0 := by
  let := hι.isFusion
  obtain ⟨a⟩ := nonempty_map_fermion_tensor_iso_unit ι
  have h := (isOdd_iff_anticentralize _).mp hX
  exact ((isOdd_iff_anticentralize _).mp hY).finrank_hom_eq_zero a (h.centralize_tensor h)

include hι in
theorem odd_squared_dim {X : M} (hX : IsOdd ι X) :
    fusionFPDim ℂ X ^ 2 =
      ((Module.finrank ℂ (𝟙_ M ⟶ X ⊗ X) +
        Module.finrank ℂ (ι.obj (SVec.oddLine ℂ) ⟶ X ⊗ X) : ℕ) : ℝ) := by
  have := hι.simple_fermion
  let ψ := SimpleClass.of (ι.obj (SVec.oddLine ℂ))
  let e : ψ.rep ≅ ι.obj (SVec.oddLine ℂ) := SimpleClass.repOfIso _
  rw [sq,← fusionFPDim_tensor,fusionFPDim_sum_simples]
  rw [sum_even hι e _ (by
    intro i hi
    rw [odd_channel_zero hι hX hi,Nat.cast_zero,zero_mul])]
  rw [fermion_fpDim e, fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ),fusionFPDim_unit,
    (Linear.homCongr ℂ (fusionUnitClassRepIso ℂ) (Iso.refl (X ⊗ X))).finrank_eq,
    (Linear.homCongr ℂ e (Iso.refl (X ⊗ X))).finrank_eq,Nat.cast_add,mul_one,mul_one]

include hι hr in
theorem odd_twist {z : ℂ} (hz : IsInvariant ι z) {i : SimpleClass M} (hi : IsOdd ι i.rep) :
    t i = z := by
  rw [hι.isInvariant_unique hz (hι.isInvariant_charge hr)]
  exact twistScalar_of_iso r i (Iso.refl _) (hι.twist_off_lines hr
    (hι.isEmpty_iso_unit_of_isOdd hi) (hι.isEmpty_iso_fermion_of_isOdd hi))

include hι hr in
theorem odd_trace {i : SimpleClass M} (hi : IsOdd ι i.rep) :
    t i * d i = selfBraidingTrace ℂ (𝟙_ M) i.rep +
      selfBraidingTrace ℂ (ι.obj (SVec.oddLine ℂ)) i.rep := by
  have hz := hι.isInvariant_charge hr
  rw [odd_twist hι hr hz hi, hι.selfBraidingTrace_add_eq_mul_sqrt hz hi,
    ← odd_squared_dim hι hi, Real.sqrt_sq (fusionFPDim_rep_pos ℂ i).le, hr]

end CatLib.TensorCategory.Sixteen
