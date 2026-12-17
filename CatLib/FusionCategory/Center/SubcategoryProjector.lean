/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 21:00:54 +08:00
-/
module

public import CatLib.FusionCategory.Center.CharacterProjector
public import CatLib.FusionCategory.TensorClosedSimples
public import CatLib.FusionCategory.Grading.TensorSupport

/-! # Character projectors supported on a fusion subcategory

Restricting the weights in the transfer operator to a closed set of
simple labels gives a projector on the same induced unit. Its trace
computes the quotient by a formal codegree of the subcategory.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Limits
open scoped Classical
namespace CatLib.ClosedSimpleClasses
open FusionCenter CharacterProjector
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {k C : Type*} [Field k] [IsAlgClosed k] [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)] (S : ClosedSimpleClasses k C) (p : PivotalStructure C)
    (χ : GrothendieckRing C →+* k)
local notation "I" => SimpleClass C
local notation "Z" => centralInductionObj k (𝟙_ C)

/-- The transfer operator for the restriction of a character. -/
def restrictedTransfer : (Z) ⟶ (Z) :=
  ∑ i : I, (if S.mem i then χ (GrothendieckRing.of i.rep) else 0) • transferEnd k p i.rep

/-- The sum of squared character values on supported simples. -/
def restrictedCodegree : k :=
  ∑ i ∈ Finset.univ.filter S.mem, χ (GrothendieckRing.of i.rep) ^ 2

private theorem restricted_reciprocity (i l : I) (hi : S.mem i) :
    ∑ j : I, (if S.mem j then χ (GrothendieckRing.of j.rep) else 0) * (fusionMultiplicity k i.rep j.rep l.rep : k) =
      χ (GrothendieckRing.of (i.repᘁ : C)) * (if S.mem l then χ (GrothendieckRing.of l.rep) else 0) := by
  have tr (j : I) : fusionMultiplicity k i.rep j.rep l.rep =
      fusionMultiplicity k (i.repᘁ : C) l.rep j.rep :=
    (congrArg (fun M => (M : Matrix (SimpleClass C) (SimpleClass C) ℕ) j l)
      (fusionMatrix_rightDual k i.rep)).symm
  have eq (j : I) (nz : fusionMultiplicity k i.rep j.rep l.rep ≠ 0) : S.mem j ↔ S.mem l := by
    refine ⟨fun hj => S.mul i j l hi hj nz, fun hl => ?_⟩
    rw [tr] at nz
    obtain ⟨f, hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero nz)
    let := mono_of_nonzero_from_simple hf
    exact (S.simple_rep _).mp (S.isTensor.of_mono f
      (S.isTensor.tensor (S.rightDual_mem ((S.simple_rep _).mpr hi)) ((S.simple_rep _).mpr hl)))
  by_cases hl : S.mem l
  · rw [ite_eq_left hl, ← map_mul, ← GrothendieckRing.of_tensor, GrothendieckRing.of_eq_sum_simples k]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases nz : fusionMultiplicity k i.rep j.rep l.rep = 0
    · have z := (tr j).symm.trans nz
      unfold fusionMultiplicity at z
      simp [z, nz]
    · rw [ite_eq_left ((eq j nz).mpr hl), tr, mul_comm]
      simp [fusionMultiplicity, zsmul_eq_mul]
  · rw [ite_eq_right hl, mul_zero]
    apply Finset.sum_eq_zero
    intro j _
    by_cases nz : fusionMultiplicity k i.rep j.rep l.rep = 0
    · simp [nz]
    · rw [ite_eq_right (mt (eq j nz).mp hl), zero_mul]

/-- Right composition by a supported transfer acts by the dual character. -/
theorem restrictedTransfer_comp (i : I) (hi : S.mem i) :
    S.restrictedTransfer p χ ≫ transferEnd k p i.rep =
      χ (GrothendieckRing.of (i.repᘁ : C)) • S.restrictedTransfer p χ := by
  unfold restrictedTransfer
  rw [Preadditive.sum_comp, Finset.smul_sum]
  simp_rw [Linear.smul_comp, transferEnd_fusion, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  simp_rw [← Nat.cast_smul_eq_nsmul k, smul_smul, ← Finset.sum_smul,
    S.restricted_reciprocity χ i l hi]

theorem restrictedTransfer_square
    (dual : ∀ i : I, S.mem i → χ (GrothendieckRing.of (i.repᘁ : C)) = χ (GrothendieckRing.of i.rep)) :
    S.restrictedTransfer p χ ≫ S.restrictedTransfer p χ =
      S.restrictedCodegree χ • S.restrictedTransfer p χ := by
  conv => lhs; arg 2; unfold restrictedTransfer
  rw [Preadditive.comp_sum, restrictedCodegree, Finset.sum_filter, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : S.mem i
  · rw [ite_eq_left hi, ite_eq_left hi, Linear.comp_smul, S.restrictedTransfer_comp p χ i hi,
      dual i hi, smul_smul, pow_two]
  · simp [hi]

/-- Only the tensor unit contributes to this trace, and every fusion
subcategory contains the unit. -/
theorem restrictedTransfer_trace (hs : p.IsSpherical) :
    underlyingPivotalTrace k p (Z) (S.restrictedTransfer p χ) =
      ∑ i : I, pivotalDimension k p i.rep ^ 2 := by
  let u := fusionUnitClass (C := C) k
  rw [restrictedTransfer, map_sum, Finset.sum_eq_single u]
  · rw [ite_eq_left (show S.mem u from S.unit), GrothendieckRing.of_iso (fusionUnitClassRepIso k),
      GrothendieckRing.of_unit, map_one, one_smul, transferEnd_unit_rep_over k]
    change quantumDimension k ((𝟙 _) ≫ p.iso.hom.app (inductionEnd (𝟙_ C))) = _
    rw [Category.id_comp]
    exact induction_unit_sum_sq_over k p hs
  · intro i _ hi
    rw [map_smul, show underlyingPivotalTrace k p (Z) (transferEnd k p i.rep) = 0 from
      transferEnd_trace_nonunit k p i hi, smul_zero]
  · simp

/-- The quotient is the pivotal dimension of an actual direct summand
of the underlying induced unit. -/
theorem restrictedCodegree_quotient (hs : p.IsSpherical)
    (dual : ∀ i : I, S.mem i → χ (GrothendieckRing.of (i.repᘁ : C)) = χ (GrothendieckRing.of i.rep))
    (ne : S.restrictedCodegree χ ≠ 0) :
    ∃ Y : C, (∑ i : I, pivotalDimension k p i.rep ^ 2) / S.restrictedCodegree χ =
      pivotalDimension k p Y := by
  let P := (S.restrictedCodegree χ)⁻¹ • S.restrictedTransfer p χ
  have idem : P ≫ P = P := by
    unfold P
    rw [Linear.smul_comp, Linear.comp_smul, S.restrictedTransfer_square p χ dual,
      smul_smul, smul_smul]
    congr 1
    field_simp
  obtain ⟨Y, eq⟩ : ∃ Y : C, underlyingPivotalTrace k p (Z) P = pivotalDimension k p Y :=
    pivotalTrace_idempotent_eq_dimension k p _ (congrArg Center.Hom.f idem)
  refine ⟨Y, ?_⟩
  rw [← eq]
  unfold P
  rw [map_smul, S.restrictedTransfer_trace p χ hs, smul_eq_mul, mul_comm, div_eq_mul_inv]

/-- Yu's dimension quotient in the spherical case. -/
theorem pivotalIndex_isIntegral (hs : p.IsSpherical) :
    IsIntegral ℤ ((∑ i : I, pivotalDimension k p i.rep ^ 2) /
      ∑ i ∈ Finset.univ.filter S.mem, pivotalDimension k p i.rep ^ 2) := by
  have dual (i : I) (_ : S.mem i) :
      pivotalCharacterOver k p (GrothendieckRing.of (i.repᘁ : C)) =
        pivotalCharacterOver k p (GrothendieckRing.of i.rep) := by
    rw [pivotalCharacterOver_of, pivotalCharacterOver_of]
    exact congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm (hs i.rep).symm
  have eq : S.restrictedCodegree (pivotalCharacterOver k p) =
      ∑ i ∈ Finset.univ.filter S.mem, pivotalDimension k p i.rep ^ 2 := by
    simp [restrictedCodegree]
  rw [← eq]
  by_cases ne : S.restrictedCodegree (pivotalCharacterOver k p) = 0
  · rw [ne, div_zero]; exact isIntegral_zero
  obtain ⟨Y, hy⟩ := S.restrictedCodegree_quotient p _ hs dual ne
  rw [hy]
  exact pivotalDimension_isIntegral k p Y

end CatLib.ClosedSimpleClasses
