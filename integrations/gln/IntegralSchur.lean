/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 10:44:23 +08:00
-/
import integrations.gln.NonvanishingReduction

/-! # Schur values over a subring with invertible Satake parameters

Apply GLN's bidiagonal matrix formula over the fraction field.
All entries, including those of the inverse, are integral over the chosen subring.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open Function Set PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues
open External.Companion Module FrobeniusOnCocyclesPart06
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open B2 ConstantExtensionBaseChange Cv.WhittakerUnfolding FunctionFieldLFunctionRoots
open Deformation
namespace Modular
variable {k K E : Type} [Field k] [Field K] [Algebra k K] [Field E] {n : ℕ}
    {N : B.HDiv k K} {φ : Fam k K n → E} {ℓ : ℕ} [Fact ℓ.Prime]

open Matrix SymmetricFunctionAlgebra

variable {L : Type} [Field L] {O : Subring L} {A : Matrix (Fin n) (Fin n) L}

theorem det_mem (h : ∀ i j, A i j ∈ O) : A.det ∈ O := by
  rw [Matrix.det_apply']
  exact O.sum_mem fun σ _ => O.mul_mem (by simp) (O.prod_mem fun j _ => h _ _)

theorem inv_mem_of_det (h : ∀ i j, A i j ∈ O) (d : A.det⁻¹ ∈ O) :
    ∀ i j, A⁻¹ i j ∈ O := by
  intro i j
  rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,Matrix.adjugate_apply]
  refine O.mul_mem d (det_mem fun p q => ?_)
  rw [updateRow_apply,Pi.single_apply]
  split_ifs <;> first | exact O.one_mem | exact O.zero_mem | exact h _ _

theorem pow_mem_entries (h : ∀ i j, A i j ∈ O) (m : ℕ) : ∀ i j, (A^m) i j ∈ O := by
  induction m with
  | zero =>
    intro i j
    rw [pow_zero,Matrix.one_apply]
    split <;> simp
  | succ m ih =>
    intro i j
    rw [pow_succ,Matrix.mul_apply]
    exact O.sum_mem fun k _ => O.mul_mem (ih _ _) (h _ _)

theorem zpow_mem_entries (h : ∀ i j, A i j ∈ O) (d : A.det⁻¹ ∈ O) (m : ℤ) :
    ∀ i j, (A^m) i j ∈ O := by
  cases m with
  | ofNat t => exact pow_mem_entries h t
  | negSucc t =>
    rw [Int.negSucc_eq,← Nat.cast_succ,Matrix.zpow_neg_natCast,← Matrix.inv_pow']
    exact pow_mem_entries (inv_mem_of_det h d) _

/-- For negative exponents the product of the parameters needs an
inverse in the coefficient ring. There is no assumption on differences
of the parameters. -/
theorem schur_mem {S : Multiset L} (c : S.card = n) (z : 0 ∉ S)
    (a : ∀ x ∈ S, x ∈ O) (d : S.prod⁻¹ ∈ O) :
    ∃ σ : (Fin n → ℤ) → L, IsSch S σ ∧ ∀ t, σ t ∈ O := by
  obtain ⟨α,h,rfl⟩ := exists_fin_enumeration_ne_zero S c z
  refine ⟨_,isSchur_bidiagonalOrbitDet h,fun t => ?_⟩
  have b (i j) : bidiagonalMatrix α i j ∈ O := by
    rw [bidiagonalMatrix,of_apply]
    split_ifs
    · exact a (α i) (Multiset.mem_map.mpr ⟨i,by simp,rfl⟩)
    · exact O.one_mem
    · exact O.zero_mem
  have e : (bidiagonalMatrix α).det⁻¹ ∈ O := by
    rw [det_of_isUpperTriangular (bidiagonalMatrix_blockTriangular α)]
    simp only [bidiagonalMatrix,of_apply,ite_true]
    exact d
  split
  · refine det_mem fun i j => ?_
    rw [of_apply,bidiagonalOrbit,mulVec,dotProduct]
    refine O.sum_mem fun u _ => O.mul_mem (zpow_mem_entries b e _ _ _) ?_
    split <;> simp
  · exact O.zero_mem

end Modular

open Lean in
run_cmd do
  for name in [``Modular.schur_mem] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
