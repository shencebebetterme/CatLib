/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 21:07:53 +08:00
-/
module

public import CatLib.FusionCategory.SmallGlobal.CubicTable

/-! # Fusion with the three simple generators -/

@[expose] public section
noncomputable section
namespace CatLib.SmallGlobal.Cubic
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
local notation "u" => fusionUnitClass (C := C) ℂ
variable {r : RibbonStructure C}
local notation "S" => r.sMatrix ℂ
local notation "d" => ribbonSimpleDimension r
local notation "f" => (fun i : SimpleClass C => fusionFPDim ℂ (SimpleClass.rep i))
local notation "F" => (fusionGlobalFPDim (C := C) ℂ:ℂ)

/-- Test a proposed simple decomposition on the columns of a modular S-matrix.
The resulting identity can be evaluated on any weight function. -/
theorem expansion (hm : r.IsModular ℂ) (i j : L) {n : ℕ} (l : Fin n → L)
    (h : ∀ k, S i k * S j k = (∑ c, S (l c) k) * d k) (v : L → ℂ) :
    ∑ m : L, (fusionMultiplicity ℂ i.rep j.rep m.rep : ℂ) * v m = ∑ c, v (l c) := by
  let N (m : L) := (fusionMultiplicity ℂ i.rep j.rep m.rep : ℂ)
  have e (k) : ∑ m, N m * S m k = ∑ c, S (l c) k := by
    apply mul_right_cancel₀ (ribbonSimpleDimension_ne_zero r k)
    rw [Finset.sum_mul,← h,sMatrix_swap r j k]
    exact (sMatrix_product r k i j).symm
  let w := (S⁻¹).mulVec v
  have eq (i : L) : v i = ∑ k, S i k * w k := by
    change _ = (S).mulVec ((S⁻¹).mulVec v) i
    rw [Matrix.mulVec_mulVec,(S).mul_nonsing_inv ((S).isUnit_iff_isUnit_det.mp
      (isUnit_sMatrix_over ℂ r hm)),Matrix.one_mulVec]
  change ∑ m, N m * v m = _
  simp only [eq,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,e,Finset.sum_mul]
  rw [Finset.sum_comm]

namespace Table
variable (T : Table r)
local notation "a" => T.A
local notation "b" => T.B
local notation "q" => T.q

omit [Fintype L] in
theorem q_product (i : Fin 3) : q i * q (i+1) = q i - 1 := by
  rw [T.step]
  linear_combination T.cubic i

omit [Fintype L] in
theorem q_shift (i : Fin 3) : q i + q (i+1) + q (i+2) = 0 := by
  have e := Equiv.sum_comp (Equiv.addLeft i) q
  change (∑ j, q (i+j)) = ∑ j, q j at e
  rw [Fin.sum_univ_three,Fin.sum_univ_three,add_zero] at e
  exact e.trans T.sm

theorem square (i : Fin 3) (v : L → ℂ) :
    ∑ m : L, (fusionMultiplicity ℂ (b i).rep (b i).rep m.rep : ℂ) * v m =
      v u + v (a 2) + v (b (i+1)) := by
  have h (k) : S (b i) k * S (b i) k =
      (∑ c, S (![u,a 2,b (i+1)] c) k) * d k := by
    rw [Fin.sum_univ_three]
    change _ = (S u k + S (a 2) k + S (b (i+1)) k) * d k
    rw [sMatrix_vacuum_over]
    obtain ⟨j,rfl⟩ := T.bij.2 k
    cases j with
    | inl j =>
      simp only [Sum.elim_inl,sMatrix_swap r (b i) (a j),sMatrix_swap r (b (i+1)) (a j),
        T.ab,T.da,T.aa,← add_assoc,T.step]
      rw [show sign 2 = 1 by rfl]
      ring
    | inr j =>
      simp only [Sum.elim_inr,T.bb,T.db,T.ab]
      rw [show sign 2 = 1 by rfl,add_comm 2 j]
      linear_combination T.q_product j - q j * T.q_shift j
  simpa [Fin.sum_univ_three] using expansion T.modular (b i) (b i) ![u,a 2,b (i+1)] h v

theorem pair (i : Fin 3) (v : L → ℂ) :
    ∑ m : L, (fusionMultiplicity ℂ (b i).rep (b (i+1)).rep m.rep : ℂ) * v m =
      v (a 1) + v (b i) := by
  have h (k) : S (b i) k * S (b (i+1)) k =
      (∑ c, S (![a 1,b i] c) k) * d k := by
    rw [Fin.sum_univ_two]
    change _ = (S (a 1) k + S (b i) k) * d k
    obtain ⟨j,rfl⟩ := T.bij.2 k
    cases j with
    | inl j =>
      simp only [Sum.elim_inl,sMatrix_swap r (b i) (a j),sMatrix_swap r (b (i+1)) (a j),
        T.ab,T.da,T.aa,← add_assoc]
      rw [show sign 1 = -1 by rfl]
      linear_combination (sign j)^2 * T.q_product (j+i)
    | inr j =>
      simp only [Sum.elim_inr,T.bb,T.db,T.ab]
      rw [show sign 1 = -1 by rfl,add_comm 1 j]
      linear_combination T.q_product j
  simpa [Fin.sum_univ_two] using expansion T.modular (b i) (b (i+1)) ![a 1,b i] h v

end Table
end CatLib.SmallGlobal.Cubic
