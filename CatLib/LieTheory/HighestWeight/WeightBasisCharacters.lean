/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 19:01:36 +08:00
-/
module

public import CatLib.LieTheory.HighestWeight.CharacterOperations
public import CatLib.LieTheory.HighestWeight.WeightCalculations
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.Dual.Basis

/-! # Tensor and dual characters of ordinary weight modules -/

@[expose] public section

namespace CatLib.LieTheory

open Module LieModule
open scoped TensorProduct
variable {K H P : Type*} [Field K] [LieRing H] [LieAlgebra K H] [LieRing.IsNilpotent H]
    [AddCommGroup P] (ev : P →+ (H → K)) (hinj : Function.Injective ev)
variable {V : Type*} [AddCommGroup V] [Module K V] [LieRingModule H V] [LieModule K H V]
    [FiniteDimensional K V] {ι : Type*} [Fintype ι]
include hinj in
omit [LieRing.IsNilpotent H] [FiniteDimensional K V] in
/-- The vectors of each weight in a weight basis span its entire simultaneous eigenspace. -/
theorem weightSpace_eq_span_basis (b : Basis ι K V) (w : ι → P)
    (hb : ∀ i, b i ∈ weightSpace V (ev (w i))) (μ : P) :
    (weightSpace V (ev μ)).toSubmodule = Submodule.span K (Set.range fun i : {i // w i = μ} ↦ b i) := by
  classical
  apply le_antisymm _ (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; simpa [← i.property] using hb i))
  intro v hv
  have diag (h : H) (i : ι) : b.repr (⁅h, v⁆) i = ev (w i) h * b.repr v i := by
    have he := congrArg (fun z : V ↦ b.repr (⁅h, z⁆) i) (b.sum_repr v).symm
    rw [he]
    simp only [lie_sum, lie_smul, (fun j ↦ (mem_weightSpace _ _).mp (hb j) h), map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, b.repr_self_apply]
    simp [mul_ite, mul_comm]
  rw [← b.sum_repr v]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : w i = μ
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
  · obtain ⟨h, hne⟩ := Function.ne_iff.mp (hinj.ne hi)
    have hcoord := diag h i
    rw [(mem_weightSpace _ _).mp hv h, map_smul] at hcoord
    change ev μ h * b.repr v i = _ at hcoord
    have hz : b.repr v i = 0 := by
      apply (mul_eq_zero.mp (show (ev (w i) h - ev μ h) * b.repr v i = 0 by
        rw [sub_mul]; exact sub_eq_zero.mpr hcoord.symm)).resolve_left (sub_ne_zero.mpr hne)
    simp [hz]

/-- The character records one monomial for each vector of a weight basis. -/
theorem formalCharacter_weightBasis (b : Basis ι K V) (w : ι → P)
    (hb : ∀ i, b i ∈ weightSpace V (ev (w i))) :
    formalCharacter V ev hinj = ∑ i, AddMonoidAlgebra.single (w i) 1 := by
  classical
  ext μ
  rw [formalCharacter_coeff]
  change ((finrank K (weightSpace V (ev μ)).toSubmodule : ℕ) : ℤ) = _
  rw [weightSpace_eq_span_basis ev hinj b w hb μ]
  have li : LinearIndependent K (fun i : {i // w i = μ} ↦ b i) :=
    b.linearIndependent.comp _ Subtype.val_injective
  rw [finrank_span_eq_card li]
  simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, Fintype.card_subtype]
  simp [Finsupp.single_apply, eq_comm, Finset.sum_boole]

/-- Multiplicativity in a pair of weight bases. -/
theorem formalCharacter_tensor_of_weightBases {W : Type*} [AddCommGroup W] [Module K W]
    [LieRingModule H W] [LieModule K H W] [FiniteDimensional K W] {κ : Type*} [Fintype κ]
    (b : Basis ι K V) (c : Basis κ K W) (a : ι → P) (d : κ → P)
    (hb : ∀ i, b i ∈ weightSpace V (ev (a i))) (hc : ∀ j, c j ∈ weightSpace W (ev (d j))) :
    formalCharacter (V ⊗[K] W) ev hinj = formalCharacter V ev hinj * formalCharacter W ev hinj := by
  rw [formalCharacter_weightBasis ev hinj b a hb, formalCharacter_weightBasis ev hinj c d hc,
    formalCharacter_weightBasis ev hinj (b.tensorProduct c) (fun ij ↦ a ij.1 + d ij.2)]
  · simp only [Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum, AddMonoidAlgebra.single_mul_single, one_mul]
    apply Finset.sum_comm
  · rintro ⟨i, j⟩
    rw [Basis.tensorProduct_apply]
    apply (mem_weightSpace ..).mpr
    intro h
    simpa using tensor_weightVector ((mem_weightSpace _ _).mp (hb i))
      ((mem_weightSpace _ _).mp (hc j)) h

/-- The dual basis negates each weight. -/
theorem formalCharacter_dual_of_weightBasis (b : Basis ι K V) (w : ι → P)
    (hb : ∀ i, b i ∈ weightSpace V (ev (w i))) :
    formalCharacter (Module.Dual K V) ev hinj = ∑ i, AddMonoidAlgebra.single (-(w i)) 1 := by
  classical
  apply formalCharacter_weightBasis ev hinj b.dualBasis
  intro i
  apply (mem_weightSpace ..).mpr
  intro h
  apply b.ext
  intro j
  rw [Module.Dual.lie_apply, (mem_weightSpace _ _).mp (hb j) h]
  by_cases he : j = i <;> simp_all [eq_comm, smul_eq_mul]
variable {W : Type*} [AddCommGroup W] [Module K W] [LieRingModule H W] [LieModule K H W] [FiniteDimensional K W]
private abbrev wtS (V : Type*) [AddCommGroup V] [Module K V] [LieRingModule H V] [LieModule K H V]
    (μ : P) := (weightSpace V (ev μ)).toSubmodule
include hinj in
omit [FiniteDimensional K V] in
private theorem wtInternal [DecidableEq P] (hw : ⨆ μ, wtS ev V μ = ⊤) :
    DirectSum.IsInternal (wtS ev V) :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    ⟨(LieSubmodule.iSupIndep_toSubmodule.mpr (iSupIndep_genWeightSpace K H V)).comp hinj |>.mono
      fun μ ↦ weightSpace_le_genWeightSpace (M := V) (ev μ), hw⟩
/-- The character of a tensor product is the product of the two characters. -/
theorem formalCharacter_tensor (hV : ⨆ μ, (weightSpace V (ev μ)).toSubmodule = ⊤)
    (hW : ⨆ μ, (weightSpace W (ev μ)).toSubmodule = ⊤) :
    formalCharacter (V ⊗[K] W) ev hinj = formalCharacter V ev hinj * formalCharacter W ev hinj := by
  classical
  let b := fun μ ↦ Module.Free.chooseBasis K (wtS ev V μ)
  let c := fun μ ↦ Module.Free.chooseBasis K (wtS ev W μ)
  let hv := wtInternal ev hinj hV
  let hw := wtInternal ev hinj hW
  let := @Fintype.ofFinite (Σ μ, Module.Free.ChooseBasisIndex K (wtS ev V μ)) (hv.collectedBasis b).linearIndependent.finite
  let := @Fintype.ofFinite (Σ μ, Module.Free.ChooseBasisIndex K (wtS ev W μ)) (hw.collectedBasis c).linearIndependent.finite
  exact formalCharacter_tensor_of_weightBases ev hinj (hv.collectedBasis b) (hw.collectedBasis c)
    Sigma.fst Sigma.fst (hv.collectedBasis_mem b) (hw.collectedBasis_mem c)
/-- A contragredient character negates all weights. -/
theorem formalCharacter_dual (hV : ⨆ μ, (weightSpace V (ev μ)).toSubmodule = ⊤) :
    formalCharacter (Module.Dual K V) ev hinj =
      AddMonoidAlgebra.mapDomainAddEquiv ℤ (Equiv.neg P) (formalCharacter V ev hinj) := by
  classical
  let b := fun μ ↦ Module.Free.chooseBasis K (wtS ev V μ)
  let hv := wtInternal ev hinj hV
  let := @Fintype.ofFinite (Σ μ, Module.Free.ChooseBasisIndex K (wtS ev V μ)) (hv.collectedBasis b).linearIndependent.finite
  rw [formalCharacter_weightBasis ev hinj (hv.collectedBasis b) Sigma.fst (hv.collectedBasis_mem b),
    formalCharacter_dual_of_weightBasis ev hinj (hv.collectedBasis b) Sigma.fst (hv.collectedBasis_mem b)]
  simp
end CatLib.LieTheory
