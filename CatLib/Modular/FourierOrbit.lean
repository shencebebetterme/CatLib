/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:02:23 +08:00
-/
module

public import CatLib.GroupTheory.FiniteFourier
public import CatLib.Modular.GaloisSecond
public import CatLib.NumberTheory.CongruenceProjection.Joint

/-! # Fourier coefficients on a permutation orbit

A Galois orbit of twist-fixed labels gives the matrix coefficients
in Palcoux, *Grothendieck rings of rank 5*, §§5.1–5.2. The Fourier
coefficients below are unnormalized.
-/

@[expose] public section
noncomputable section
namespace CatLib.CongruenceProjection
open scoped MatrixGroups InnerProductSpace ComplexConjugate Classical
open FiniteFourier
variable {L G : Type*} [Fintype L] [Group G] [Fintype G]
local notation "V" => EuclideanSpace ℂ L

theorem basisVector_expansion (v : V) : v = ∑ i : L, v i • basisVector i := by
  ext j
  change v j = EuclideanSpace.projₗ j (∑ i : L, v i • basisVector i)
  simp [map_sum, basisVector]

theorem action_coordinate (g : V ≃ₗᵢ[ℂ] V) (v : V) (j : L) :
    g v j = ∑ i, v i * g (basisVector i) j := by
  change EuclideanSpace.projₗ j (g v) = _
  conv_lhs => rw [basisVector_expansion v, map_sum, map_sum]
  simp only [map_smul]
  rfl

/-- The Fourier vector on a distinguished family of labels. -/
def orbitVector (X : G ↪ L) (η : G →* ℂˣ) : V :=
  ∑ i, (η i : ℂ) • basisVector (X i)

theorem orbitVector_norm_sq (X : G ↪ L) (η : G →* ℂˣ) :
    ‖orbitVector X η‖^2 = (Fintype.card G:ℝ) :=
  norm_sq_orbit X (fun i => (η i:ℂ)) (character_norm_one η)

theorem orbitVector_inner (X : G ↪ L) (η : G →* ℂˣ) (v : V) :
    inner ℂ (orbitVector X η⁻¹) v = ∑ i, (η i : ℂ) * v (X i) := by
  rw [orbitVector, sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  have eq : conj ((η⁻¹ i : ℂˣ):ℂ) = (η i:ℂ) := by
    change conj (↑(η i)⁻¹:ℂ) = _
    rw [Units.val_inv_eq_inv_val, Complex.inv_eq_conj (character_norm_one η i), Complex.conj_conj]
  rw [inner_smul_left, eq]
  simp [basisVector, EuclideanSpace.inner_single_left]

theorem orbitVector_coord (X : G ↪ L) (η : G →* ℂˣ) (g : V ≃ₗᵢ[ℂ] V) (j : L) :
    g (orbitVector X η) j = ∑ i, (η i : ℂ) * g (basisVector (X i)) j := by
  change EuclideanSpace.projₗ j (g (orbitVector X η)) = _
  simp only [orbitVector, map_sum, map_smul]
  rfl

theorem orbitVector_coefficient (X : G ↪ L) (η : G →* ℂˣ) (g : V ≃ₗᵢ[ℂ] V)
    (f : G → ℂ) (block : ∀ i j, g (basisVector (X i)) (X j) = f (i*j)) :
    inner ℂ (orbitVector X η⁻¹) (g (orbitVector X η)) =
      (Fintype.card G:ℂ) * ∑ i, (η i:ℂ) * f i := by
  have term (j : G) : (η j:ℂ) * g (orbitVector X η) (X j) = ∑ i, (η i:ℂ) * f i := by
    rw [orbitVector_coord, Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulRight j)
      (fun i => (η i:ℂ) * f i)]
    apply Finset.sum_congr rfl
    intro i _
    rw [block, show Equiv.mulRight j i = i*j by rfl, map_mul, Units.val_mul]
    ring
  rw [orbitVector_inner]
  simp only [term, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

variable {N : ℕ} [NeZero N] {θ : L → ℂ} {S : L → L → ℂ}
    (M : CongruenceMatrices (N:=N) θ S) (X : G ↪ L)
    (π : (ZMod N)ˣ →* G)
    (fixed : ∀ i, θ (X i) = 1)
    (move : ∀ (u : (ZMod N)ˣ) i, M.action (diagonal u⁻¹) (basisVector (X i)) =
      basisVector (X (π u * i)))
local notation "R" => ZMod N
local notation "s" => inversion R

include move in
omit [NeZero N] [Fintype G] in
theorem CongruenceMatrices.orbit_diagonal (η : G →* ℂˣ) (u : Rˣ) :
    ∃ e : Equiv.Perm G,
      (∀ i, M.action (diagonal u) (basisVector (X i)) = basisVector (X (e i))) ∧
      ∀ i, (η i:ℂ) = MulChar.ofUnitHom (η.comp π) u * (η (e i):ℂ) := by
  refine ⟨Equiv.mulLeft (π u⁻¹), fun i => ?_, fun i => ?_⟩
  · rw [show Equiv.mulLeft (π u⁻¹) i = π u⁻¹ * i by rfl]
    simpa only [inv_inv] using move u⁻¹ i
  · rw [MulChar.ofUnitHom_coe, MonoidHom.comp_apply, show Equiv.mulLeft (π u⁻¹) i = π u⁻¹ * i by rfl]
    rw [← Units.val_mul, ← map_mul η, ← mul_assoc, ← map_mul π, mul_inv_cancel, map_one, one_mul]

include fixed move in
omit [NeZero N] in
theorem CongruenceMatrices.orbit_type (η : G →* ℂˣ) :
    UpperType M.action (MulChar.ofUnitHom (η.comp π)) 1 (orbitVector X η) :=
  M.orbit_upper_type _ 1 X (fun i => (η i:ℂ)) (by simp [fixed])
    (M.orbit_diagonal X π move η)

include fixed move in
/-- The full joint estimate on the two unnormalized Fourier sums. -/
theorem CongruenceMatrices.orbit_joint
    (x y : G → ℂ) (first : ∀ i j, S (X i) (X j) = x (i*j))
    (second : ∀ i j, M.second (basisVector (X i)) (X j) = y (i*j))
    (η : G →* ℂˣ) (l m : ℂ) :
    let χ : DirichletCharacter ℂ N := MulChar.ofUnitHom (η.comp π)
    Real.sqrt χ.conductor *
      ‖l * (∑ i, (η i:ℂ) * x i) + m * (∑ i, (η i:ℂ) * y i)‖ ≤
        jointNumerator χ.conductor (χ.primitiveCharacter 2) l m := by
  intro χ
  have hv : UpperType M.action χ 1 (orbitVector X η) := M.orbit_type X π fixed move η
  have hw : UpperType M.action χ⁻¹ 1 (orbitVector X η⁻¹) := by
    have eq : χ⁻¹ = MulChar.ofUnitHom ((η⁻¹).comp π) := by
      apply MulChar.ext
      intro u
      simp only [χ, MulChar.inv_apply_eq_inv', MulChar.ofUnitHom_coe, MonoidHom.comp_apply]
      exact (Units.val_inv_eq_inv_val _).symm
    rw [eq]
    exact M.orbit_type X π fixed move η⁻¹
  have norm_eq : ‖orbitVector X η⁻¹‖ = ‖orbitVector X η‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      ((orbitVector_norm_sq X η⁻¹).trans (orbitVector_norm_sq X η).symm)
  have h := hv.joint_bound hw l m
  rw [← M.second_apply, orbitVector_coefficient X η _ x
      (fun i j => (M.inversion_coord ..).trans (first i j)),
    orbitVector_coefficient X η _ y second, norm_eq, ← sq, orbitVector_norm_sq,
    mul_left_comm l, mul_left_comm m, ← mul_add, norm_mul, Complex.norm_natCast,
    mul_left_comm, mul_comm _ (Fintype.card G:ℝ)] at h
  exact (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr Fintype.card_pos)).mp h

end CatLib.CongruenceProjection
