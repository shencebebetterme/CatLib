/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 00:19:56 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Orbits
public import CatLib.FusionCategory.Fermionic.Orthogonality

/-! # The normalized quotient matrix is unitary -/

@[expose] public section
noncomputable section
namespace CatLib.Fermionic.Sector
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical ComplexConjugate
open scoped Matrix
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
  [Fintype (SimpleClass C)] {r : RibbonStructure C}
local notation "L" => SimpleClass C
local notation "S" => r.sMatrix ℂ
local notation "d" => ribbonSimpleDimension r
local notation "t" => twistScalar ℂ r
local notation "u" => fusionUnitClass (C := C) ℂ
local notation "D" => ∑ a : L, d a ^ 2

variable (B : Sector r)

/-- Square root of half the global dimension. -/
def scale (_B : Sector r) : ℂ :=
  ↑(Real.sqrt ((∑ i : L, fusionFPDim ℂ i.rep ^ 2) / 2))

theorem scale_ne : B.scale ≠ 0 := by
  have : Nonempty L := ⟨u⟩
  have p : 0 < ∑ i : L, fusionFPDim ℂ i.rep ^ 2 :=
    Finset.sum_pos (fun i _ => pow_pos (fusionFPDim_rep_pos ℂ i) 2) Finset.univ_nonempty
  unfold scale
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (half_pos p)).ne'

theorem scale_real : conj B.scale = B.scale := Complex.conj_ofReal _

theorem scale_sq : D = 2 * B.scale ^ 2 := by
  have p : 0 ≤ ∑ i : L, fusionFPDim ℂ i.rep ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold scale
  have e (i : L) : d i = (fusionFPDim ℂ i.rep : ℂ) := B.positive i
  simp_rw [e, ← Complex.ofReal_pow, ← Complex.ofReal_sum, Real.sq_sqrt (by positivity :
    0 ≤ (∑ i : L, fusionFPDim ℂ i.rep ^ 2) / 2)]
  push_cast
  ring

/-- The unnormalized reduced S-matrix. -/
def reduced : Matrix B.Label B.Label ℂ := Matrix.of fun i j => S i.val j.val

/-- The quotient matrix in the unitary normalization. -/
def normalized : Matrix B.Label B.Label ℂ :=
  Matrix.of fun i j => S i.val j.val / B.scale

theorem reduced_rows (i j : B.Label) :
    ∑ a : B.Label, B.reduced i a * conj (B.reduced j a) =
      if i = j then B.scale ^ 2 else 0 := by
  apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
  have h := B.doubled (fun a => S i.val a * conj (S j.val a)) (by intro a; simp [B.right])
  rw [B.orthogonal, ite_eq_right (B.distinct i j), add_zero, B.scale_sq, Subtype.val_inj,
    ← mul_ite_zero] at h
  by_cases he : i = j <;> simp only [he, ite_true, ite_false] at h ⊢ <;> exact h.symm

theorem unitary : B.normalized * B.normalizedᴴ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  change ∑ a : B.Label, (S i.val a.val / B.scale) * conj (S j.val a.val / B.scale) = _
  simp only [map_div₀, B.scale_real, div_mul_div_comm, ← Finset.sum_div, ← sq]
  change (∑ a : B.Label, B.reduced i a * conj (B.reduced j a)) / B.scale ^ 2 = _
  rw [B.reduced_rows]
  split <;> simp [B.scale_ne]

theorem invertible : IsUnit B.reduced := by
  have h : B.reduced * B.reducedᴴ = B.scale ^ 2 • (1 : Matrix B.Label B.Label ℂ) := by
    ext i j
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    simpa only [Matrix.conjTranspose_apply, starRingEnd_apply, mul_ite, mul_one, mul_zero]
      using B.reduced_rows i j
  apply isUnit_of_mul_isUnit_left (y := B.reducedᴴ)
  rw [h]
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [Matrix.det_smul, Matrix.det_one, mul_one]
  exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ (pow_ne_zero 2 B.scale_ne))

end CatLib.Fermionic.Sector
