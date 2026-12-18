/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 20:52:14 +08:00
-/
module

public import CatLib.FusionRing.Grading.PowerSupport
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-! # Peripheral eigenvalues of a generating element

The transpose of the left multiplication matrix acts on linear
functionals. A peripheral eigenfunctional achieves the dimension bound
at the unit and hence on every power. Its phases form a group grading.
No commutativity of the ring is assumed.
-/

@[expose] public section
noncomputable section
open scoped Classical Matrix
namespace CatLib
variable {I A : Type*} [Fintype I] [Ring A]

namespace PositiveBasis
variable (B : PositiveBasis I A)

/-- Spectrum of left multiplication in the distinguished basis. -/
def leftSpectrum (x : A) : Set ℂ :=
  spectrum ℂ ((Algebra.leftMulMatrix B.basis x).map (Int.castRingHom ℂ))

/-- A left eigenvector is equivalently an integral-linear functional. -/
theorem mem_leftSpectrum_iff (x : A) (μ : ℂ) :
    μ ∈ B.leftSpectrum x ↔
      ∃ v : A →ₗ[ℤ] ℂ, v ≠ 0 ∧ ∀ y : A, v (x * y) = μ * v y := by
  let M := (Algebra.leftMulMatrix B.basis x).map (Int.castRingHom ℂ)
  have row (v : A →ₗ[ℤ] ℂ) (j : I) :
      (Mᵀ *ᵥ (fun i => v (B.basis i))) j = v (x * B.basis j) := by
    conv => rhs; rw [← B.basis.sum_repr (x * B.basis j), map_sum]
    simp only [map_smul]
    simp [M, Matrix.mulVec, dotProduct, Algebra.leftMulMatrix_eq_repr_mul, zsmul_eq_mul]
  change μ ∈ spectrum ℂ M ↔ _
  rw [← Matrix.spectrum_transpose M, ← Matrix.spectrum_toLin',
    ← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro h
    obtain ⟨w, hw, nw⟩ := h.exists_hasEigenvector
    have eq : Mᵀ *ᵥ w = μ • w := Module.End.mem_eigenspace_iff.mp hw
    let v := B.basis.constr ℤ w
    have base : (fun i => v (B.basis i)) = w := funext fun i => B.basis.constr_basis ℤ w i
    refine ⟨v, fun z => nw (by rw [← base, z]; rfl), ?_⟩
    have ex : v.comp (LinearMap.mul ℤ A x) = μ • v := by
      apply B.basis.ext
      intro j
      change v (x * B.basis j) = μ * v (B.basis j)
      rw [← row, base, eq]
      exact congrArg (μ * ·) (congrFun base j).symm
    exact fun y => DFunLike.congr_fun ex y
  · rintro ⟨v, nv, eq⟩
    let w := fun i => v (B.basis i)
    have ev : Mᵀ *ᵥ w = μ • w := funext fun j => (row v j).trans (eq _)
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := w)
      ⟨Module.End.mem_eigenspace_iff.mpr ev, fun z => nv ?_⟩
    exact B.basis.ext fun j => congrFun z j

/-- The index of imprimitivity counts distinct peripheral eigenvalues. -/
def imprimitivityIndex (x : A) : ℕ :=
  Nat.card {μ : ℂ // μ ∈ B.leftSpectrum x ∧ ‖μ‖ = B.fpDim x}

end PositiveBasis

namespace BasedRingData
variable (B : BasedRingData I A) (hu : B.IsUnital) {x : A}
    (hx : ∀ i, 0 ≤ B.basis.repr x i) (gen : B.PowerGenerates x)
local notation "d" => B.fpDimRingHom hu (B.isTransitive_of_unital hu)

include hu hx in
/-- A maximizing coordinate for a peripheral eigenfunctional propagates
its phase to every constituent reached by multiplication. -/
theorem peripheral_maximum {z : ℂ} (hz : ‖z‖ = 1)
    (v : A →ₗ[ℤ] ℂ) (nv : v ≠ 0) (eig : ∀ y, v (x * y) = z * (B.fpDim x : ℂ) * v y) :
    ∃ (j : I) (c : ℂ), 0 < ‖c‖ ∧ v (B.basis j) = c * ((d) (B.basis j) : ℂ) ∧
      ∀ (n : ℕ) (y : A), (∀ i, 0 ≤ B.basis.repr y i) → ∀ t : ℂ,
        ‖t‖ = ‖c‖ → v y = t * ((d) y : ℂ) → ∀ i : I,
        B.basis.repr (x ^ n * y) i ≠ 0 →
        v (B.basis i) = z ^ n * t * ((d) (B.basis i) : ℂ) := by
  have pos (i : I) : 0 < (d) (B.basis i) :=
    B.fpDim_basis_pos hu (B.isTransitive_of_unital hu) i
  have pow (n : ℕ) (y : A) :
      v (x ^ n * y) = (z * (B.fpDim x : ℂ)) ^ n * v y := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_assoc, eig, ih, pow_succ', mul_assoc (z * _)]
  have ex : ∃ i, v (B.basis i) ≠ 0 := by
    by_contra! all
    exact nv (B.basis.ext all)
  obtain ⟨a, na⟩ := ex
  let : Nonempty I := ⟨a⟩
  let D := B.fpDimRingHom hu (B.isTransitive_of_unital hu)
  obtain ⟨j, _, max⟩ := Finset.exists_max_image Finset.univ
    (fun i => ‖v (B.basis i)‖ / D (B.basis i)) Finset.univ_nonempty
  let c := v (B.basis j) / (D (B.basis j) : ℂ)
  have norm : ‖c‖ = ‖v (B.basis j)‖ / D (B.basis j) := by
    unfold c
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pos j)]
  have nc : 0 < ‖c‖ := norm.symm ▸
    (div_pos (norm_pos_iff.mpr na) (pos a)).trans_le (max a (Finset.mem_univ _))
  have bound (i) : ‖v (B.basis i)‖ ≤ ‖c‖ * D (B.basis i) := by
    rw [norm]
    exact (div_le_iff₀ (pos i)).mp (max i (Finset.mem_univ _))
  have step (n : ℕ) (y : A) (hy : ∀ i, 0 ≤ B.basis.repr y i) (t : ℂ)
      (nt : ‖t‖ = ‖c‖) (ty : v y = t * (D y : ℂ)) (i : I)
      (hi : B.basis.repr (x ^ n * y) i ≠ 0) :
      v (B.basis i) = z ^ n * t * (D (B.basis i) : ℂ) := by
    have nn : ‖z ^ n * t‖ = ‖c‖ := by rw [norm_mul, norm_pow, hz, one_pow, one_mul, nt]
    apply B.eq_of_dimension_bound D v (B.mul_coords_nonneg (B.pow_coords_nonneg hx n) hy)
      (norm_pos_iff.mp (nn.symm ▸ nc)) (by rw [nn]; exact bound) _ hi
    rw [pow, ty, map_mul, map_pow, Complex.ofReal_mul, Complex.ofReal_pow]
    change (z * (D x : ℂ)) ^ n * _ = _
    ring
  exact ⟨j,c,nc,(div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (pos j).ne')).symm,step⟩

include hu hx gen in
/-- Equality in the dimension bound propagates from a maximizing
coordinate back to the unit, then to every constituent of every power. -/
theorem eigenfunctional_on_power {z : ℂ} (hz : ‖z‖ = 1)
    (v : A →ₗ[ℤ] ℂ) (nv : v ≠ 0) (eig : ∀ y, v (x * y) = z * (B.fpDim x : ℂ) * v y) :
    v 1 ≠ 0 ∧ ∀ i (n : ℕ), B.basis.repr (x ^ n) i ≠ 0 →
      v (B.basis i) = z ^ n * v 1 * (B.fpDim (B.basis i) : ℂ) := by
  obtain ⟨j,c,nc,value,step⟩ := B.peripheral_maximum hu hx hz v nv eig
  let D := B.fpDimRingHom hu (B.isTransitive_of_unital hu)
  obtain ⟨u, he⟩ := hu
  obtain ⟨m, hm⟩ := gen (B.dual j)
  have co : B.coeff (B.dual j) j u ≠ 0 := by
    simpa only [B.dual_involutive j] using (B.coeff_dual_unit he (B.dual j)).trans_ne one_ne_zero
  have unit := B.mul_coord_ne_zero (B.pow_coords_nonneg hx m) (B.basis_coords_nonneg j) hm
    (by simp : B.basis.repr (B.basis j) j ≠ 0) co
  have first := step m _ (B.basis_coords_nonneg j) c rfl value u unit
  rw [he, map_one D, Complex.ofReal_one, mul_one] at first
  have n1 : ‖v 1‖ = ‖c‖ := by rw [first, norm_mul, norm_pow, hz, one_pow, one_mul]
  have ne : v 1 ≠ 0 := norm_pos_iff.mp (n1.symm ▸ nc)
  refine ⟨ne, fun i n hi => ?_⟩
  exact step n 1 B.one_nonneg (v 1) n1 (by simp) i (by simpa using hi)

include hu hx gen in
/-- Each constituent of the nth power has phase z to the nth power. -/
theorem peripheral_phase {z : ℂ} (hz : ‖z‖ = 1)
    (ev : z * (B.fpDim x : ℂ) ∈ B.leftSpectrum x) :
    ∃ f : I → ℂ, ∀ i (n : ℕ), B.basis.repr (x ^ n) i ≠ 0 → f i = z ^ n := by
  obtain ⟨v, nv, eig⟩ := (B.mem_leftSpectrum_iff x _).mp ev
  obtain ⟨ne, eq⟩ := B.eigenfunctional_on_power hu hx gen hz v nv eig
  refine ⟨fun i => v (B.basis i) / (v 1 * (B.fpDim (B.basis i) : ℂ)), ?_⟩
  intro i n hi
  have pos := B.fpDim_basis_pos hu (B.isTransitive_of_unital hu) i
  rw [div_eq_iff (mul_ne_zero ne (Complex.ofReal_ne_zero.mpr pos.ne')), ← mul_assoc]
  exact eq i n hi

end BasedRingData
end CatLib
