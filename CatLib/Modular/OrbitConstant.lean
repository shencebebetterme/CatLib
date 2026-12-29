/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:04:23 +08:00
-/
module

public import CatLib.Modular.FourierOrbit
public import CatLib.NumberTheory.CongruenceProjection.Centered

/-! # The constant coefficient and complementary rows

These are the two projection arguments of Palcoux, *Grothendieck rings of
rank 5*, Lemma 5.3, pp. 8–9 in an arbitrary congruence representation.
-/

@[expose] public section
noncomputable section
namespace CatLib.CongruenceProjection
open scoped MatrixGroups InnerProductSpace ComplexConjugate Classical
open FiniteFourier
set_option backward.isDefEq.respectTransparency false
variable {L G : Type*} [Fintype L] [Group G] [Fintype G]
local notation "V" => EuclideanSpace ℂ L

theorem orbitVector_trace (X : G ↪ L) (g : V ≃ₗᵢ[ℂ] V)
    (f : G → ℂ) (block : ∀ i j, g (basisVector (X i)) (X j) = f (i*j)) :
    (inner ℂ (orbitVector X 1) (g (orbitVector X 1))).re =
      (Fintype.card G:ℝ) * ∑ i, (f i).re := by
  have h := congrArg Complex.re (orbitVector_coefficient X 1 g f block)
  simpa only [show (1 : G →* ℂˣ)⁻¹ = 1 by ext; simp, MonoidHom.one_apply, Units.val_one, one_mul, Complex.mul_re,
    Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, Complex.re_sum] using h

/-- Bessel's inequality for the orbit vector together with any complementary
family of rows on which the coefficient is constant across the orbit. -/
theorem orbitVector_complement (X : G ↪ L) (g : V ≃ₗᵢ[ℂ] V)
    (f : G → ℂ) (block : ∀ i j, g (basisVector (X i)) (X j) = f (i*j))
    {O : Type*} [Fintype O] (Y : O ↪ L) (disjoint : ∀ i j, X i ≠ Y j)
    (a : O → ℂ) (cross : ∀ i j, g (basisVector (X i)) (Y j) = a j) :
    (∑ i, (f i).re)^2 + Fintype.card G * ∑ j, ‖a j‖^2 ≤ 1 := by
  let k : ℝ := Fintype.card G
  let Q := ∑ i, (f i).re
  let v := orbitVector X 1
  let w := g v - (Q:ℂ) • v
  have dot : (inner ℂ v (g v)).re = k*Q := orbitVector_trace X g f block
  have rev : (inner ℂ (g v) v).re = k*Q := by rw [← inner_conj_symm, Complex.conj_re, dot]
  have nv : ‖v‖^2 = k := orbitVector_norm_sq X 1
  have nw : ‖w‖^2 = k - k*Q^2 := by
    unfold w
    rw [norm_sub_sq (𝕜 := ℂ), g.norm_map, norm_smul, mul_pow, nv,
      inner_smul_right, RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, rev,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  have zero (j : O) : v (Y j) = 0 := by
    change EuclideanSpace.projₗ (Y j) (orbitVector X 1) = 0
    rw [orbitVector, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    change (↑((1 : G →* ℂˣ) i) : ℂ) • basisVector (X i) (Y j) = 0
    simp [basisVector, (disjoint i j).symm]
  have coeff (j : O) : ‖inner ℂ (basisVector (Y j)) w‖^2 = k^2 * ‖a j‖^2 := by
    have eq : g v (Y j) = (Fintype.card G:ℂ) * a j := by
      rw [show v = orbitVector X 1 from rfl, orbitVector_coord]
      simp [cross]
    have c : w (Y j) = (Fintype.card G:ℂ) * a j := by
      change g v (Y j) - (Q:ℂ) * v (Y j) = _
      rw [eq, zero, mul_zero, sub_zero]
    simp [basisVector, EuclideanSpace.inner_single_left, c, mul_pow, k]
  have on : Orthonormal ℂ (fun j => basisVector (Y j)) :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := L)).comp _ Y.injective
  have bessel := on.sum_inner_products_le (s := Finset.univ) w
  simp only [coeff, ← Finset.mul_sum, nw] at bessel
  have kp : 0 < k := Nat.cast_pos.mpr Fintype.card_pos
  change Q^2 + k * ∑ j, ‖a j‖^2 ≤ 1
  apply (mul_le_mul_iff_right₀ kp).mp
  linarith only [bessel]

/-- Simultaneous constant-coefficient inequality for a twist-fixed orbit and
an invariant vector with coordinate one on that orbit. -/
theorem CongruenceMatrices.orbit_constant {N : ℕ} [NeZero N]
    {θ : L → ℂ} {S : L → L → ℂ} (M : CongruenceMatrices (N:=N) θ S)
    (X : G ↪ L) (π : (ZMod N)ˣ →* G)
    (fixed : ∀ i, θ (X i) = 1)
    (move : ∀ (u : (ZMod N)ˣ) i, M.action (diagonal u⁻¹) (basisVector (X i)) =
      basisVector (X (π u * i)))
    (x y : G → ℂ) (first : ∀ i j, S (X i) (X j) = x (i*j))
    (second : ∀ i j, M.second (basisVector (X i)) (X j) = y (i*j))
    (w : V) {n : ℝ} (hn : 0 < n) (nw : ‖w‖^2 = n) (dot : ∀ i, w (X i) = 1)
    (sw : M.action (inversion (ZMod N)) w = w) (tw : M.action (upper 2) w = w) :
    let k : ℝ := Fintype.card G
    (∑ i, (y i).re) ≤ 1 ∧
      2*|(∑ i, (x i).re) - k/n| + 2*(k/n) - 1 ≤ ∑ i, (y i).re := by
  have h := M.orbit_type X π fixed move 1
  have triv : MulChar.ofUnitHom ((1 : G →* ℂˣ).comp π) = (1:DirichletCharacter ℂ N) := by
    apply MulChar.ext
    intro u
    rw [MulChar.ofUnitHom_coe, MulChar.one_apply_coe]; rfl
  rw [triv] at h
  have hv : UpperType M.action 1 2 (orbitVector X 1) := ⟨h.upper_fixed _, h.eigen⟩
  have hvw : (inner ℂ w (orbitVector X 1)).re = (Fintype.card G:ℝ) := by
    have eq := orbitVector_inner X 1 w
    rw [← inner_conj_symm, Complex.conj_re]
    simp only [show (1 : G →* ℂˣ)⁻¹ = 1 by ext; simp, MonoidHom.one_apply, Units.val_one, dot, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one] at eq
    rw [eq, Complex.natCast_re]
  refine hv.centered_bound sw tw (Nat.cast_pos.mpr Fintype.card_pos) hn
    (orbitVector_norm_sq X 1) nw hvw (orbitVector_trace X _ x ?_) ?_
  · intro i j
    rw [M.inversion_coord, first]
  · simpa only [M.second_apply] using orbitVector_trace X M.second y second

end CatLib.CongruenceProjection
