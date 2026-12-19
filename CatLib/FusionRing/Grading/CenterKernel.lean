/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:21:09 +08:00
-/
module

public import CatLib.FusionRing.Grading.PeripheralCharacters
public import CatLib.FusionRing.Analysis.Spectrum
public import CatLib.FusionRing.Dimension.FusionFPDimension

/-! # Character kernels of adjoint products -/

@[expose] public section
noncomputable section
namespace CatLib.BasedRingData
open Matrix
open scoped Classical
variable {I A : Type*} [Fintype I] [Ring A] (B : BasedRingData I A)
  (hu : B.IsUnital) (χ : A →+* ℂ)
set_option backward.isDefEq.respectTransparency false
local notation "d" => B.fpDimRingHom hu (B.isTransitive_of_unital hu)
include hu

theorem character_basis_bound (i : I) : ‖χ (B.basis i)‖ ≤ B.fpDim (B.basis i) := by
  let M := Algebra.leftMulMatrix B.basis (B.basis i)
  let R := M.map (Int.castRingHom ℝ)
  let Z := M.map (Int.castRingHom ℂ)
  obtain ⟨v,pos,reg,_⟩ := B.exists_unique_complex_regular hu (B.isTransitive_of_unital hu)
  have he : R *ᵥ v = B.fpDim (B.basis i) • v := by
    ext j
    simpa [R,M,Matrix.mulVec,dotProduct,Algebra.leftMulMatrix_eq_repr_mul] using (reg.2 (B.basis i) j).1
  have mem : χ (B.basis i) ∈ B.leftSpectrum (B.basis i) := by
    refine (B.mem_leftSpectrum_iff _ _).mpr ⟨χ.toIntLinearMap,fun e => ?_,fun y => map_mul χ _ y⟩
    exact (one_ne_zero : (1:ℂ) ≠ 0) ((map_one χ).symm.trans (LinearMap.congr_fun e 1))
  obtain ⟨w,hw,eq⟩ := (mem_spectrum_iff_mulVec_eigen Z _).mp mem
  have cm : R.map Complex.ofReal = Z := by ext; simp [R,Z]
  apply norm_eigenvalue_le_of_positive_eigenvector R _ pos he hw (cm.symm ▸ eq)
  intro j b
  change 0 ≤ ((M j b : ℤ) : ℝ)
  rw [show M j b = _ from Algebra.leftMulMatrix_eq_repr_mul _ _ _ _]
  exact_mod_cast B.mul_nonneg i b j

theorem adjoint_values (i : I) :
    χ (B.basis i * B.basis (B.dual i)) = ((‖χ (B.basis i)‖^2:ℝ):ℂ) ∧
      B.fpDim (B.basis i * B.basis (B.dual i)) = B.fpDim (B.basis i)^2 := by
  constructor
  · rw [map_mul,B.character_star hu,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  exact (map_mul (d) _ _).trans (by change B.fpDim _ * B.fpDim _ = _; rw [B.fpDim_dual,sq])

theorem kernel_adjoint_iff (i : I) :
    χ (B.basis i * B.basis (B.dual i)) = (B.fpDim (B.basis i * B.basis (B.dual i)) : ℂ) ↔
      ‖χ (B.basis i)‖ = B.fpDim (B.basis i) := by
  obtain ⟨a,b⟩ := B.adjoint_values hu χ i
  rw [a,b,Complex.ofReal_inj,sq_eq_sq₀ (norm_nonneg _)
    (B.fpDim_basis_pos hu (B.isTransitive_of_unital hu) i).le]

theorem kernel_adjoint_sum_iff :
    χ (∑ i, B.basis i * B.basis (B.dual i)) =
      (B.fpDim (∑ i, B.basis i * B.basis (B.dual i)) : ℂ) ↔
      ∀ i, ‖χ (B.basis i)‖ = B.fpDim (B.basis i) := by
  rw [map_sum,map_sum]
  simp only [(fun i => (B.adjoint_values hu χ i).1),(fun i => (B.adjoint_values hu χ i).2),
    ← Complex.ofReal_sum,Complex.ofReal_inj]
  rw [Finset.sum_eq_sum_iff_of_le (fun i _ => pow_le_pow_left₀ (norm_nonneg _)
    (B.character_basis_bound hu χ i) 2)]
  simp [sq_eq_sq₀ (norm_nonneg _) (B.fpDim_basis_pos hu (B.isTransitive_of_unital hu) _).le]
end CatLib.BasedRingData
