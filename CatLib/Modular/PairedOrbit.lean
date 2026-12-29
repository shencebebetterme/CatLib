/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:36:50 +08:00
-/
module

public import CatLib.Modular.FourierOrbit
public import CatLib.NumberTheory.CongruenceProjection.Centered

/-! # A pair of translated orbits in the constant-coefficient estimate

The signed sector uses differences of basis vectors. The square norms
are therefore twice the two cardinalities. This is the linear algebra of
Palcoux, *Grothendieck rings of rank 5*, Lemma 5.3.
-/

@[expose] public section
noncomputable section
namespace CatLib.CongruenceProjection
open scoped Classical InnerProductSpace MatrixGroups
set_option backward.isDefEq.respectTransparency false
variable {L H G : Type*} [Fintype L] [Fintype H] [Group G] [Fintype G]
    (J : Equiv.Perm L)
local notation "V" => EuclideanSpace ℂ L

/-- Sum of the differences of all pairs in a family. -/
def pairedVector (Y : H ↪ L) : V :=
  ∑ i, basisVector (Y i) - ∑ i, basisVector (J (Y i))

/-- The corresponding combination of four matrix entries. -/
def pairedEntry (A : L → L → ℂ) (i j : L) : ℂ :=
  A i j - A (J i) j - (A i (J j) - A (J i) (J j))

variable (Y : H ↪ L) (sep : ∀ i j, Y i ≠ J (Y j))

theorem pairedVector_inner (v : V) :
    inner ℂ (pairedVector J Y) v = ∑ i, (v (Y i) - v (J (Y i))) := by
  simp [pairedVector, inner_sub_left, sum_inner, basisVector,
    EuclideanSpace.inner_single_left, Finset.sum_sub_distrib]

include sep in
omit [Fintype L] in
theorem pairedVector_at (i : H) :
    pairedVector J Y (Y i) = 1 ∧ pairedVector J Y (J (Y i)) = -1 := by
  have eval (l : L) : pairedVector J Y l =
      ∑ j, basisVector (Y j) l - ∑ j, basisVector (J (Y j)) l := by
    change EuclideanSpace.projₗ l (pairedVector J Y) = _
    simp only [pairedVector, map_sub, map_sum]
    rfl
  have rev (j : H) : J (Y i) ≠ Y j := (sep j i).symm
  simp [eval, basisVector, Y.injective.eq_iff, J.injective.eq_iff, sep i, rev]

include sep in
theorem pairedVector_norm_sq :
    ‖pairedVector J Y‖^2 = 2 * Fintype.card H := by
  rw [← inner_self_eq_norm_sq (𝕜:=ℂ), pairedVector_inner]
  simp [fun i => (pairedVector_at J Y sep i).1,
    fun i => (pairedVector_at J Y sep i).2, mul_comm]
  ring

theorem pairedVector_coefficient (U : V ≃ₗᵢ[ℂ] V) (A : L → L → ℂ)
    (entry : ∀ i j, U (basisVector i) j = A i j) :
    inner ℂ (pairedVector J Y) (U (pairedVector J Y)) =
      ∑ j, ∑ i, pairedEntry J A (Y i) (Y j) := by
  have eval (l : L) : U (pairedVector J Y) l =
      ∑ i, A (Y i) l - ∑ i, A (J (Y i)) l := by
    change EuclideanSpace.projₗ l (U (pairedVector J Y)) = _
    simp only [pairedVector, map_sub, map_sum, ← entry]
    rfl
  simp only [pairedVector_inner, eval, pairedEntry, Finset.sum_sub_distrib]

theorem pairedVector_trace (X : G ↪ L) (U : V ≃ₗᵢ[ℂ] V) (A : L → L → ℂ)
    (entry : ∀ i j, U (basisVector i) j = A i j) (a : G → ℂ)
    (block : ∀ i j, pairedEntry J A (X i) (X j) = 2 * a (i*j)) :
    (inner ℂ (pairedVector J X) (U (pairedVector J X))).re =
      2 * Fintype.card G * ∑ i, (a i).re := by
  have row (j : G) : ∑ i, a (i*j) = ∑ i, a i := Equiv.sum_comp (Equiv.mulRight j) a
  rw [pairedVector_coefficient J X U A entry]
  simp only [block, ← Finset.mul_sum, row, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Complex.mul_re, Complex.re_sum, Complex.natCast_re, Complex.natCast_im, zero_mul,
    show (2:ℂ).re = 2 by norm_num, show (2:ℂ).im = 0 by norm_num, sub_zero]
  ring

variable {N : ℕ} [NeZero N] {θ : L → ℂ} {S : L → L → ℂ}
    (M : CongruenceMatrices (N:=N) θ S)
local notation "w" => pairedVector J Y
local notation "s" => inversion (ZMod N)

include sep in
omit [NeZero N] in
theorem pairedVector_inversion
    (rows : ∀ j, ∑ i, pairedEntry J S (Y i) (Y j) = 2) :
    M.action s w = w := by
  have h := pairedVector_coefficient J Y (M.action s) S M.inversion_coord
  simp only [rows, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  have a : (inner ℂ w (M.action s w)).re = 2 * Fintype.card H := by
    rw [h]
    simp [Complex.mul_re, mul_comm]
  have z := norm_sub_sq (𝕜:=ℂ) w (M.action s w)
  rw [LinearIsometryEquiv.norm_map, pairedVector_norm_sq J Y sep] at z
  change _ = 2 * (Fintype.card H:ℝ) - 2 * (inner ℂ w (M.action s w)).re +
    2 * Fintype.card H at z
  rw [a] at z
  have h0 : ‖w - M.action s w‖^2 = 0 := by linarith
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))).symm

omit [NeZero N] in
theorem pairedVector_upper (period : ∀ i, θ (Y i)^2 = 1 ∧ θ (J (Y i))^2 = 1) :
    M.action (upper 2) w = w := by
  have a (i : H) : M.action (upper 2) (basisVector (Y i)) = basisVector (Y i) := by
    simpa only [Nat.cast_ofNat] using M.upper_fixed_basis 2 (Y i) (period i).1
  have b (i : H) : M.action (upper 2) (basisVector (J (Y i))) = basisVector (J (Y i)) := by
    simpa only [Nat.cast_ofNat] using M.upper_fixed_basis 2 (J (Y i)) (period i).2
  simp only [pairedVector, map_sub, map_sum, a, b]

omit [NeZero N] in
theorem pairedVector_type (X : G ↪ L) (π : (ZMod N)ˣ →* G)
    (period : ∀ i, θ (X i)^2 = 1 ∧ θ (J (X i))^2 = 1)
    (move : ∀ (u : (ZMod N)ˣ) i, M.action (diagonal u⁻¹) (basisVector (X i)) =
      basisVector (X (π u * i)) ∧ M.action (diagonal u⁻¹) (basisVector (J (X i))) =
      basisVector (J (X (π u * i)))) :
    UpperType M.action 1 2 (pairedVector J X) := by
  refine ⟨by simpa only [Nat.cast_ofNat] using pairedVector_upper J X M period, ?_⟩
  intro u
  have mv (i : G) := move u⁻¹ i
  simp only [inv_inv] at mv
  simp only [MulChar.one_apply_coe, one_smul, pairedVector, map_sub, map_sum,
    fun i => (mv i).1, fun i => (mv i).2]
  exact congrArg₂ (· - ·)
    (Equiv.sum_comp (Equiv.mulLeft (π u⁻¹)) (fun i => basisVector (X i)))
    (Equiv.sum_comp (Equiv.mulLeft (π u⁻¹)) (fun i => basisVector (J (X i))))

include sep in
/-- Constant-coefficient inequalities for the signed translates. -/
theorem CongruenceMatrices.paired_constant (X : G ↪ L) (π : (ZMod N)ˣ →* G)
    (member : ∀ i, ∃ j, X i = Y j)
    (period : ∀ j, θ (Y j)^2 = 1 ∧ θ (J (Y j))^2 = 1)
    (move : ∀ (u : (ZMod N)ˣ) i, M.action (diagonal u⁻¹) (basisVector (X i)) =
      basisVector (X (π u * i)) ∧ M.action (diagonal u⁻¹) (basisVector (J (X i))) =
      basisVector (J (X (π u * i))))
    (rows : ∀ j, ∑ i, pairedEntry J S (Y i) (Y j) = 2)
    (x y : G → ℂ)
    (first : ∀ i j, pairedEntry J S (X i) (X j) = 2 * x (i*j))
    (second : ∀ i j, pairedEntry J (fun a b => M.second (basisVector a) b) (X i) (X j) =
      2 * y (i*j)) :
    let k : ℝ := Fintype.card G
    let n : ℝ := Fintype.card H
    (∑ i, (y i).re) ≤ 1 ∧
      2*|(∑ i, (x i).re) - k/n| + 2*(k/n) - 1 ≤ ∑ i, (y i).re := by
  intro k n
  have sepX (i j : G) : X i ≠ J (X j) := by
    obtain ⟨a, ha⟩ := member i
    obtain ⟨b, hb⟩ := member j
    rw [ha, hb]
    exact sep a b
  have perX (i : G) : θ (X i)^2 = 1 ∧ θ (J (X i))^2 = 1 := by
    obtain ⟨a, ha⟩ := member i
    rw [ha]
    exact period a
  have dot : (inner ℂ w (pairedVector J X)).re = 2 * k := by
    have term (i : G) : w (X i) - w (J (X i)) = 2 := by
      obtain ⟨a, ha⟩ := member i
      rw [ha, (pairedVector_at J Y sep a).1, (pairedVector_at J Y sep a).2]
      norm_num
    rw [← inner_conj_symm, Complex.conj_re, pairedVector_inner]
    simp [term, k, mul_comm]
  let : Nonempty H := ⟨(member 1).choose⟩
  have hp : 0 < 2*k := mul_pos (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)
  have hn : 0 < 2*n := mul_pos (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)
  have hv := pairedVector_type J M X π perX move
  have t := pairedVector_trace J X (M.action s) S M.inversion_coord x first
  have q := pairedVector_trace J X M.second _ (fun _ _ => rfl) y second
  rw [M.second_apply] at q
  have h := hv.centered_bound (pairedVector_inversion J Y sep M rows)
    (pairedVector_upper J Y M period) hp hn (pairedVector_norm_sq J X sepX)
    (pairedVector_norm_sq J Y sep) dot t q
  rwa [mul_div_mul_left _ _ (two_ne_zero : (2:ℝ)≠0)] at h

end CatLib.CongruenceProjection
