/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 20:07:04 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.Subcategory

/-! # The regular matrix of a fusion subcategory

Weight left multiplication by each subcategory simple by its FP dimension.
The resulting real matrix squares to the subcategory dimension times itself.
See EGNO, *Tensor Categories*, §3.3 and Lemma 8.21.6.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Matrix
open scoped Classical
namespace CatLib
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
  [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "d" => (fun i : I => fusionFPDim k (SimpleClass.rep i))

/-- Left multiplication by a simple object, with real coefficients. -/
def realFusionMatrix (i : I) : Matrix I I ℝ := (Nat.castRingHom ℝ).mapMatrix (fusionMatrix k i.rep)

theorem realFusionMatrix_mul (i j : I) : realFusionMatrix k i * realFusionMatrix k j =
    ∑ l : I, realFusionMatrix k i l j • realFusionMatrix k l := by
  have h := congrArg (Nat.castRingHom ℝ).mapMatrix (fusionMatrix_mul_eq_sum k i.rep j.rep)
  simp only [map_mul, map_sum, map_nsmul] at h
  refine h.trans (Finset.sum_congr rfl fun l _ => ?_)
  ext a b
  change fusionMultiplicity k i.rep j.rep l.rep • (fusionMatrix k l.rep a b : ℝ) = (fusionMatrix k i.rep l j : ℝ) * _
  rw [nsmul_eq_mul]
  rfl

theorem realFusionMatrix_dual (i : I) : realFusionMatrix k (fusionDualClass k i) = (realFusionMatrix k i)ᵀ := by
  ext a b
  have h := congrArg (fun M : Matrix I I ℤ => M a b) (simpleFusionMatrix_dual k i)
  change (fusionMatrix k (fusionDualClass k i).rep a b : ℤ) = (fusionMatrix k i.rep b a : ℤ) at h
  change (fusionMatrix k (fusionDualClass k i).rep a b : ℝ) = (fusionMatrix k i.rep b a : ℝ)
  exact_mod_cast h

omit [Fintype I] in
theorem fpDim_dualClass (i : I) : d (fusionDualClass k i) = d i := by
  let := simple_rightDual k i.rep
  exact (fusionFPDim_iso k (SimpleClass.repOfIso (i.repᘁ : C))).trans (fusionFPDim_dual_rep k i)

theorem realFusionMatrix_unitColumn (i j : I) :
    realFusionMatrix k i j (fusionUnitClass k) = if j = i then 1 else 0 := by
  have h := simpleFusionMatrix_unitColumn k i j
  change (fusionMatrix k i.rep j (fusionUnitClass k) : ℤ) = _ at h
  change (fusionMatrix k i.rep j (fusionUnitClass k) : ℝ) = _
  by_cases e : j = i <;> simp [e] at h ⊢ <;> exact_mod_cast h

theorem fpDim_mul_simple (i j : I) : ∑ l : I, realFusionMatrix k i l j * d l = d i * d j := by
  have h := congrArg (fusionFPCharacter (C := C) k) (GrothendieckRing.of_eq_sum_simples k (i.rep ⊗ j.rep))
  simpa [realFusionMatrix, fusionMatrix, fusionMultiplicity, zsmul_eq_mul, fusionFPDim_tensor] using h.symm

theorem realFusionMatrix_mulVec_fpDim (i : I) : realFusionMatrix k i *ᵥ d = d i • d := by
  funext j
  have h := fpDim_mul_simple k (fusionDualClass k i) j
  change (∑ l : I, realFusionMatrix k i j l * d l) = d i * d j
  simpa only [realFusionMatrix_dual, transpose_apply, fpDim_dualClass] using h

namespace ClosedSimpleClasses
local notation "Sub" => ClosedSimpleClasses k C

/-- The regular element of a fusion subcategory acting on ambient simple classes. -/
def regularMatrix (S : Sub) : Matrix I I ℝ := ∑ i ∈ Finset.univ.filter S.mem, d i • realFusionMatrix k i

variable {k}
theorem realFusionMatrix_mul_regularMatrix (S : Sub) (i : I) (hi : S.mem i) :
    realFusionMatrix k i * S.regularMatrix k = d i • S.regularMatrix k := by
  classical
  let M := realFusionMatrix (C := C) k
  let A := Finset.univ.filter S.mem
  have coeff (j : I) : ∑ l ∈ A, d l * M i j l = if S.mem j then d i * d j else 0 := by
    split
    next hj =>
      have vanish (l : I) (hl : l ∉ A) : M i j l = 0 := by
        have eq := congrArg (fun m : Matrix I I ℝ => m l j) (realFusionMatrix_dual k i)
        change M (fusionDualClass k i) l j = M i j l at eq
        rw [← eq]
        change (fusionMultiplicity k _ _ _ : ℝ) = 0
        exact_mod_cast (not_ne_iff.mp fun h => hl (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, S.mul _ _ _ (S.dual _ hi) hj h⟩))
      calc
        _ = ∑ l : I, d l * M i j l := Finset.sum_subset (Finset.subset_univ A) fun l _ h => by rw [vanish l h, mul_zero]
        _ = _ := by
          have e := congrFun (realFusionMatrix_mulVec_fpDim k i) j
          simpa only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_comm] using e
    next hj =>
      apply Finset.sum_eq_zero
      intro l hl
      have hz : fusionMultiplicity k i.rep l.rep j.rep = 0 :=
        not_ne_iff.mp fun h => hj (S.mul i l j hi (Finset.mem_filter.mp hl).2 h)
      change _ * (fusionMultiplicity k i.rep l.rep j.rep : ℝ) = 0
      rw [hz, Nat.cast_zero, mul_zero]
  change M i * (∑ l ∈ A, d l • M l) = d i • ∑ l ∈ A, d l • M l
  simp_rw [Finset.mul_sum, Matrix.mul_smul, show ∀ l, M i * M l = _ from realFusionMatrix_mul k i,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  change (∑ j : I, (∑ l ∈ A, d l * M i j l) • M j) = _
  simp_rw [coeff]
  simp [A, Finset.sum_filter, ite_smul, zero_smul]

theorem regularMatrix_square (S : Sub) :
    S.regularMatrix k * S.regularMatrix k = S.fpDim • S.regularMatrix k := by
  conv_lhs => lhs; unfold regularMatrix
  rw [Finset.sum_mul, S.fpDim_eq_sum, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Matrix.smul_mul, S.realFusionMatrix_mul_regularMatrix i (Finset.mem_filter.mp hi).2, smul_smul, sq]

theorem regularMatrix_nonneg (S : Sub) (i j : I) : 0 ≤ S.regularMatrix k i j := by
  simp only [regularMatrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_nonneg fun l _ => mul_nonneg (fusionFPDim_rep_pos k l).le (Nat.cast_nonneg _)

theorem regularMatrix_symmetric (S : Sub) : (S.regularMatrix k)ᵀ = S.regularMatrix k := by
  let inv := fusionDualClass (C := C) k
  let e := (fusionDualClass_involutive (C := C) k).toPerm
  have mem (i : I) : S.mem (inv i) ↔ S.mem i :=
    ⟨fun h => (fusionDualClass_involutive k i) ▸ S.dual _ h, S.dual i⟩
  ext i j
  change S.regularMatrix k j i = S.regularMatrix k i j
  simp only [regularMatrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [Finset.sum_filter]
  refine (Equiv.sum_comp e (fun l => if S.mem l then d l * realFusionMatrix k l j i else 0)).symm.trans (Finset.sum_congr rfl fun l _ => ?_)
  change (if S.mem (inv l) then d (inv l) * realFusionMatrix k (inv l) j i else 0) = _
  rw [mem, fpDim_dualClass, realFusionMatrix_dual, transpose_apply]

theorem regularMatrix_unitColumn (S : Sub) (j : I) :
    S.regularMatrix k j (fusionUnitClass k) = if S.mem j then d j else 0 := by
  classical
  simp [regularMatrix, Matrix.sum_apply, Matrix.smul_apply, realFusionMatrix_unitColumn, smul_eq_mul,
    mul_ite, Finset.sum_ite_eq]

theorem regularMatrix_mulVec (S : Sub) : S.regularMatrix k *ᵥ d = S.fpDim • d := by
  classical
  rw [regularMatrix, Matrix.sum_mulVec, S.fpDim_eq_sum, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.smul_mulVec, realFusionMatrix_mulVec_fpDim, smul_smul, sq]

/-- Regular matrices commute if the simple objects of the two subcategories commute pairwise. -/
theorem regularMatrix_comm_of_simpleIso (S T : Sub)
    (h : ∀ i j : I, S.mem i → T.mem j → Nonempty (i.rep ⊗ j.rep ≅ j.rep ⊗ i.rep)) : Commute (S.regularMatrix k) (T.regularMatrix k) := by
  have comm (i j : I) (hi : S.mem i) (hj : T.mem j) : Commute (realFusionMatrix k i) (realFusionMatrix k j) := by
    change _ * _ = _ * _
    rw [realFusionMatrix_mul, realFusionMatrix_mul]
    apply Finset.sum_congr rfl
    intro l _
    exact congrArg (fun a : ℕ => (a : ℝ) • realFusionMatrix k l)
      (Linear.homCongr k (Iso.refl l.rep) (h i j hi hj).some).finrank_eq
  unfold regularMatrix
  apply Commute.sum_left
  intro i hi
  apply Commute.sum_right
  intro j hj
  exact ((comm i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2).smul_left _).smul_right _


theorem regularMatrix_comm [BraidedCategory C] (S T : Sub) : Commute (S.regularMatrix k) (T.regularMatrix k) :=
  S.regularMatrix_comm_of_simpleIso T (fun i j _ _ => ⟨β_ i.rep j.rep⟩)

end ClosedSimpleClasses
end CatLib
