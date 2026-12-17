/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 17:02:58 +08:00
-/
module

public import CatLib.FusionRing.Table.Laws

public import Mathlib.LinearAlgebra.Matrix.Gershgorin
public import CatLib.LinearAlgebra.MonomialRelations
import Mathlib.Tactic

/-! # Finite order from the Anderson–Moore–Vafa equations

Use the equations of EGNO §8.18.1 with input labels `i, i*, i` and output
`i`. Their exponent matrix is strictly diagonally dominant. Its nonzero
integer determinant annihilates every twist, independently of the dimensions.
-/

@[expose] public section
noncomputable section
namespace CatLib.Vafa

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The integer exponent matrix in the specialized Vafa equations. -/
def exponentMatrix (N : ι → ℕ) (A : ι → ι → ℕ) : Matrix ι ι ℤ :=
  Matrix.diagonal (fun i => (4 * N i : ℤ)) - Matrix.of fun i j => (A i j : ℤ)

theorem exponentMatrix_det_ne_zero (N : ι → ℕ) (A : ι → ι → ℕ)
    (hp : ∀ i, 0 < N i) (hs : ∀ i, ∑ j, A i j = 3 * N i) :
    (exponentMatrix N A).det ≠ 0 := by
  let M := exponentMatrix N A
  let B := (Int.castRingHom ℝ).mapMatrix M
  have hB : B.det ≠ 0 := by
    apply det_ne_zero_of_sum_row_lt_diag
    intro i
    have row : (∑ j ∈ Finset.univ.erase i, A i j) + A i i = 3 * N i :=
      (Finset.sum_erase_add _ _ (Finset.mem_univ i)).trans (hs i)
    have row' : (∑ j ∈ Finset.univ.erase i, (A i j : ℝ)) + A i i = 3 * (N i : ℝ) := by
      exact_mod_cast row
    have hd : (A i i : ℝ) ≤ 4 * N i := by
      exact_mod_cast (show A i i ≤ 4 * N i by omega)
    have hoff (j) (hj : j ∈ Finset.univ.erase i) : ‖B i j‖ = (A i j : ℝ) := by
      simp [B, M, exponentMatrix, Ne.symm (Finset.ne_of_mem_erase hj)]
    rw [Finset.sum_congr rfl hoff]
    have diag : B i i = 4 * (N i : ℝ) - A i i := by simp [B, M, exponentMatrix]
    rw [diag, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hd)]
    linarith [show 0 < (N i : ℝ) by exact_mod_cast hp i]
  intro hz
  apply hB
  change ((Int.castRingHom ℝ).mapMatrix (exponentMatrix N A)).det = 0
  rw [← RingHom.map_det, hz, map_zero]

/-- Multiplying the additive equations by the adjugate gives a common annihilator,
including when the coefficient group itself has torsion. -/
theorem det_smul_eq_zero {H : Type*} [AddCommGroup H] (B : Matrix ι ι ℤ) (x : ι → H)
    (h : ∀ i, ∑ j, B i j • x j = 0) (i : ι) : B.det • x i = 0 :=
  CatLib.det_smul_eq_zero_of_relations B x h i

/-- The absolute determinant is a common order bound for all twists. -/
theorem finiteOrder_of_rows {G : Type*} [CommGroup G] (θ : ι → G)
    (N : ι → ℕ) (A : ι → ι → ℕ) (hp : ∀ i, 0 < N i)
    (hs : ∀ i, ∑ j, A i j = 3 * N i)
    (hr : ∀ i, θ i ^ (4 * N i) = ∏ j, θ j ^ A i j) (i : ι) : IsOfFinOrder (θ i) := by
  let x (j : ι) := Additive.ofMul (θ j)
  have hx (a) : ∑ j, exponentMatrix N A a j • x j = 0 := by
    have hrow := congrArg Additive.ofMul (hr a)
    rw [ofMul_prod, ofMul_pow] at hrow
    simp only [ofMul_pow] at hrow
    simp [exponentMatrix, Matrix.diagonal_apply, sub_smul, Finset.sum_sub_distrib,
      ite_smul, x, sub_eq_zero]
    rw [show (4 : ℤ) * N a = ((4 * N a : ℕ) : ℤ) by push_cast; rfl, natCast_zsmul]
    exact hrow
  exact isOfFinOrder_iff_zpow_eq_one.mpr ⟨_, exponentMatrix_det_ne_zero N A hp hs,
    congrArg Additive.toMul (det_smul_eq_zero _ x hx i)⟩

variable {n : ℕ} (t : FusionTable n)

/-- Multiplicity of the channel `p` in the bracketing `(ij)m → r`. -/
def channel (i j m r p : Fin n) : ℕ := t i j p * t p m r

/-- The four-label multiplicative relation of Theorem 8.18.1. -/
def Equations {G : Type*} [CommGroup G] (θ : Fin n → G) : Prop :=
  ∀ i j m r, (θ i * θ j * θ m * θ r) ^ (∑ p, channel t i j m r p) =
    ∏ p, θ p ^ (channel t i j m r p + channel t i m j r p + channel t j m i r p)

/-- The categorical Vafa equations and invariance of twists under duality imply
finite order for each label of any commutative fusion table. -/
theorem finiteOrder_of_equations {u d} (ht : t.Laws u d)
    (comm : ∀ i j r, t i j r = t j i r) {G : Type*} [CommGroup G] (θ : Fin n → G)
    (dual : ∀ i, θ (d i) = θ i) (h : Equations t θ) (i : Fin n) : IsOfFinOrder (θ i) := by
  let N (a) := ∑ p, channel t a (d a) a a p
  let A (a p) := channel t a (d a) a a p + channel t a a (d a) a p + channel t (d a) a a a p
  have cycle (a b c r) : ∑ p, channel t a b c r p = ∑ p, channel t b c a r p := by
    unfold channel
    rw [ht.assoc a b c r]
    exact Finset.sum_congr rfl fun p _ => by rw [comm a p r]
  apply finiteOrder_of_rows θ N A _ _ _ i
  · intro a
    have hterm : channel t a (d a) a a u = 1 := by simp [channel, ht.leftUnit, ht.coeff_unit]
    exact lt_of_lt_of_le (by omega : 0 < channel t a (d a) a a u)
      (Finset.single_le_sum (fun p _ => Nat.zero_le (channel t a (d a) a a p)) (Finset.mem_univ u))
  · intro a
    simp only [A, N, Finset.sum_add_distrib]
    rw [← cycle a (d a) a a, cycle a a (d a) a]
    omega
  · intro a
    have hh := h a (d a) a a
    rw [dual, show θ a * θ a * θ a * θ a = θ a ^ 4 by simp [pow_succ], ← pow_mul] at hh
    exact hh

end CatLib.Vafa
