/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 18:50:35 +08:00
-/
module

public import CatLib.FusionRing.Analysis.RealMatrices

/-! # The dimension character of a fusion algebra

The Perron argument in Proposition 2.6 of Liu, Palcoux and Wu for
arbitrary real nonnegative structure constants. We use a weighted sum
of right multiplications so the converse applies to Fourier weights too.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionAlgebraBasis
open scoped Classical
open Finset Matrix
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
  (B : FusionAlgebraBasis I A)

theorem simultaneous_eigen {q v : I → ℝ} {r : ℝ} (hq : ∀ i, 0 < q i)
    (hv : ∀ i, 0 < v i) (hu : v B.unit = 1) (ev : B.rightSum q *ᵥ v = r • v) :
    (∀ i, v (B.dual i) = v i) ∧ ∀ i, B.left i *ᵥ v = v i • v := by
  have : Nonempty I := ⟨B.unit⟩
  have h (i : I) : B.left i *ᵥ v = v (B.dual i) • v := by
    have h0 : B.rightSum q *ᵥ B.left i *ᵥ v = r • B.left i *ᵥ v := by
      rw [mulVec_mulVec,← B.left_rightSum,← mulVec_mulVec,ev,mulVec_smul]
    obtain ⟨c,hc⟩ := PositiveMatrix.eigenvector_proportional _ (B.rightSum_pos hq) hv ev h0
    have h1 := hc B.unit
    change ∑ j, B.coeff i j B.unit * v j = _ at h1
    have h2 (j : I) : i = B.dual j ↔ j = B.dual i := by
      constructor <;> rintro rfl <;> exact (B.dual_dual _).symm
    simp [B.coeff_unit,h2,hu] at h1
    rw [h1]
    exact funext hc
  have hs (i : I) : v (B.dual i) = v i := by
    have h0 : v ⬝ᵥ v ≠ 0 := fun h => (hv B.unit).ne' (congrFun (dotProduct_self_eq_zero.mp h) _)
    apply mul_right_cancel₀ h0
    change v (B.dual i) • (v ⬝ᵥ v) = v i • (v ⬝ᵥ v)
    rw [← dotProduct_smul,← h,dotProduct_mulVec,← smul_dotProduct,← B.dual_dual i,
      ← h,B.left_dual,vecMul_transpose,B.left_dual]
  exact ⟨hs,fun i => by rw [h,hs]⟩

variable {B} (w : B.Weights)

namespace Weights

omit [StarModule ℂ A] in
/-- The weights extend to an algebra character on the original product. -/
def Multiplicative : Prop :=
  ∀ i j, w.value i * w.value j = ∑ k, B.coeff i j k * w.value k

theorem multiplicative_iff :
    w.Multiplicative ↔ ∀ i, B.left i *ᵥ w.value = w.value i • w.value := by
  constructor
  · intro h i
    ext k
    change ∑ j, B.coeff i j k * w.value j = w.value i * w.value k
    simpa only [w.dual,← B.coeff_frobenius i] using (h (B.dual i) k).symm
  · intro h i j
    have e := congrFun (h (B.dual i)) j
    change ∑ k, B.coeff (B.dual i) k j * w.value k = w.value (B.dual i) * w.value j at e
    simpa only [w.dual,← B.coeff_frobenius i] using e.symm

theorem multiplicative_of_eigen {r : ℝ}
    (h : B.rightSum w.value *ᵥ w.value = r • w.value) : w.Multiplicative :=
  w.multiplicative_iff.mpr (B.simultaneous_eigen w.pos w.pos w.unit h).2

omit [StarModule ℂ A] in
theorem Multiplicative.one_le {w : B.Weights} (h : w.Multiplicative) (i : I) :
    1 ≤ w.value i := by
  have e := h (B.dual i) i
  have hle := single_le_sum (f := fun k => B.coeff (B.dual i) i k * w.value k)
    (fun k _ => mul_nonneg (B.coeff_nonneg _ _ _) (w.pos k).le) (mem_univ B.unit)
  rw [← e,w.dual,B.coeff_unit,ite_eq_left rfl,one_mul,w.unit] at hle
  nlinarith [w.pos i]

theorem Multiplicative.unique {w q : B.Weights} (hw : w.Multiplicative)
    (hq : q.Multiplicative) (i : I) : w.value i = q.value i := by
  have : Nonempty I := ⟨B.unit⟩
  have h0 : q.value ⬝ᵥ w.value ≠ 0 :=
    (sum_pos (fun j _ => mul_pos (q.pos j) (w.pos j)) univ_nonempty).ne'
  apply mul_right_cancel₀ h0
  change w.value i • (q.value ⬝ᵥ w.value) = q.value i • (q.value ⬝ᵥ w.value)
  rw [← dotProduct_smul,← w.multiplicative_iff.mp hw,dotProduct_mulVec,← mulVec_transpose,
    ← B.left_dual,q.multiplicative_iff.mp hq,q.dual,smul_dotProduct]

end Weights

variable (B)

theorem exists_multiplicative : ∃ w : B.Weights, w.Multiplicative := by
  have : Nonempty I := ⟨B.unit⟩
  have pos : ∀ _ : I, 0 < (1 : ℝ) := fun _ => one_pos
  obtain ⟨r,v,_,hv,ev⟩ := PositiveMatrix.exists_positive_eigenvector _ (B.rightSum_pos pos)
  let d := (v B.unit)⁻¹ • v
  have hd (i : I) : 0 < d i := mul_pos (inv_pos.mpr (hv _)) (hv _)
  have hu : d B.unit = 1 := inv_mul_cancel₀ (hv _).ne'
  have ed : B.rightSum (fun _ => 1) *ᵥ d = r • d := by
    unfold d
    rw [mulVec_smul,ev,smul_comm]
  obtain ⟨du,e⟩ := B.simultaneous_eigen pos hd hu ed
  let w : B.Weights := ⟨d,hd,du,hu⟩
  exact ⟨w,w.multiplicative_iff.mpr e⟩

/-- The canonical choice of Fourier weights from the algebra alone. -/
def fpWeights : B.Weights := B.exists_multiplicative.choose

theorem fpWeights_multiplicative : B.fpWeights.Multiplicative :=
  B.exists_multiplicative.choose_spec

/-- The canonical extension in the converse to Theorem 2.17. -/
def fourierPair := B.fpWeights.bialgebra

end CatLib.FusionAlgebraBasis
