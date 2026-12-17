/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 02:25:54 +08:00
-/
module

public import CatLib.NumberTheory.BraidReduction
public import CatLib.Modular.CongruenceCoordinates
public import Mathlib.Algebra.CharP.Reduced
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-! # Bad reduction at every prime of the exact twist level

The CRT idempotent `m` for the `p`-part of `N` singles out two braiding
unipotents in `SL₂(ℤ/N)`. Their eigenvalues become one in characteristic `p`.
If the normalization factor of `S` survived, braid rigidity would make
`T^m` commute with `S`, contradicting minimality of the twist level.
-/

@[expose] public section
noncomputable section
namespace CatLib.CongruenceProjection
open scoped MatrixGroups Classical

variable {N p : ℕ}

/-- The projector `m = (1,0)` for `N = p^a * b` is nonzero and killed by `p^a`. -/
theorem exists_primary_projector [NeZero N] (hp : p.Prime) (dvd : p ∣ N) :
    ∃ m a : ℕ, (m : ZMod N) * m = m ∧ N ∣ m * p^a ∧ ¬ N ∣ m := by
  obtain ⟨a,b,hb,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (NeZero.ne N) p hp.ne_one
  have co := (hp.coprime_iff_not_dvd.mpr hb).pow_left a
  obtain ⟨m,h₁,h₀⟩ := Nat.chineseRemainder co 1 0
  refine ⟨m,a,?_,?_,?_⟩
  · rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff, eq, ← Nat.modEq_and_modEq_iff_modEq_mul co]
    exact ⟨by simpa using h₁.mul_left m, by simpa using (h₀.mul h₀).trans (by simpa using h₀.symm)⟩
  · rw [eq, mul_comm m]
    exact Nat.mul_dvd_mul_left _ (Nat.modEq_zero_iff_dvd.mp h₀)
  · intro d
    have h : p ∣ p^a := (hp.dvd_mul.mp (eq ▸ dvd : p ∣ p^a * b)).resolve_right hb
    exact hp.not_dvd_one ((Nat.modEq_zero_iff_dvd.mp
      (h₁.symm.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_trans (by rw [eq]; exact dvd_mul_right _ _) d)))) |>
        dvd_trans h)

variable {B : Type*} [CommRing B]

/-- Upper and opposite lower shears braid at every idempotent parameter `u² = u`. -/
theorem braid_shears {u : B} (e : u * u = u) :
    upper u * lower (-u) * upper u = lower (-u) * upper u * lower (-u) := by
  apply Subtype.ext
  change !![1,u;0,1] * !![1,0;-u,1] * !![1,u;0,1] =
    !![1,0;-u,1] * !![1,u;0,1] * !![1,0;-u,1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, e, add_mul]

theorem inversion_shear (u : B) : inversion B * upper u = lower (-u) * inversion B := by
  apply Subtype.ext
  change !![0,-1;1,0] * !![1,u;0,1] = !![1,0;-u,1] * !![0,-1;1,0]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

variable {L : Type*} [Fintype L] {θ : L → ℂ} {S : L → L → ℂ}
  (M : CongruenceMatrices (N := N) θ S)

/-- The matrix of the shear `U(m)` is the diagonal `T^m`. -/
theorem CongruenceMatrices.upper_matrix (m : ℕ) :
    coordinateMatrix (M.action (upper (m : ZMod N))) = Matrix.diagonal (fun i => θ i ^ m) := by
  ext i j
  rw [coordinateMatrix_apply, upper_coord_pow]
  by_cases h : i = j <;> simp [basisVector, h]

include M in
/-- A scaled inversion matrix `A = D S` intertwines the upper and lower shears.
Clearing denominators gives an integral braid pair when `A⁴ = d • 1`. -/
theorem CongruenceMatrices.scaled_braid {m : ℕ} (e : (m : ZMod N) * m = m)
    (D d : ℂ) (A X : Matrix L L ℂ)
    (a : ∀ i j, A i j = D * S j i) (ha : A ^ 4 = d • 1)
    (x : X = Matrix.diagonal (fun i => θ i ^ m)) :
    (d • X) * (A * X * A^3) * (d • X) = A * X * A^3 * (d • X) * (A * X * A^3) := by
  let ρ := coordinateMatrix.comp M.action
  let Y := ρ (lower (-(m : ZMod N)))
  have hs : A = D • ρ (inversion (ZMod N)) := by
    ext i j
    exact (a i j).trans (congrArg (D * ·) ((coordinateMatrix_apply _ i j).trans
      (M.inversion_coord j i)).symm)
  have hx : X = ρ (upper (m : ZMod N)) := x.trans (M.upper_matrix m).symm
  have h : A * X = Y * A := by
    rw [hs, hx, smul_mul_assoc, mul_smul_comm]
    unfold Y
    rw [← map_mul, ← map_mul, inversion_shear]
  have hy : A * X * A^3 = d • Y := by
    rw [h, mul_assoc, ← pow_succ', ha, mul_smul_comm, mul_one]
  have hb : X * Y * X = Y * X * Y := by
    rw [hx]
    simpa only [map_mul] using congrArg ρ (braid_shears e)
  rw [hy]
  simp only [smul_mul_assoc, mul_smul_comm, hb]

local notation "O" => integralClosure ℤ ℂ

variable [NeZero N] {K : Type*} [CommRing K] [IsDomain K] [CharP K p]

include M in
/-- Every reduction of algebraic integers in characteristic `p ∣ N` kills
the scale `D` if `D S` has integral entries and the vacuum row has full support. -/
theorem CongruenceMatrices.scale_eq_zero (hp : p.Prime) (dvd : p ∣ N)
    (f : O →+* K) (D : O) (dn : (D : ℂ) ≠ 0)
    (hS : ∀ i j, IsIntegral ℤ ((D : ℂ) * S i j))
    (h4 : (Matrix.of fun i j => S j i)^4 = 1)
    (u : L) (vac : θ u = 1) (full : ∀ i, S u i ≠ 0)
    (exactLevel : ∀ m : ℕ, (∀ i, θ i ^ m = 1) → N ∣ m) : f D = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨m,a,e,kill,nonzero⟩ := exists_primary_projector hp dvd
  let t (i : L) : O := ⟨θ i ^ m, (IsIntegral.of_pow (NeZero.pos N)
    (show IsIntegral ℤ (θ i ^ N) by rw [M.upper_pow_level]; exact isIntegral_one)).pow m⟩
  let A : Matrix L L O := Matrix.of fun i j => ⟨(D : ℂ) * S j i, hS j i⟩
  let X := Matrix.diagonal t
  let ι : O →+* ℂ := (integralClosure ℤ ℂ).val.toRingHom
  have inj : Function.Injective (ι.mapMatrix (m := L)) :=
    fun _ _ eq => Matrix.ext fun i j => Subtype.ext (congrArg (· i j) eq)
  have sm (d : O) (B : Matrix L L O) : ι.mapMatrix (d • B) = ι d • ι.mapMatrix B := by
    ext i j
    simp
  have ha : A^4 = D^4 • (1 : Matrix L L O) := by
    apply inj
    rw [map_pow, sm, map_one, map_pow, show ι.mapMatrix A =
      ι D • Matrix.of (fun i j => S j i) from rfl, smul_pow, h4]
  have red (i) : f (t i) = 1 := by
    apply iterateFrobenius_inj K p a
    rw [map_one, iterateFrobenius_def, ← map_pow]
    have z : t i ^ (p ^ a) = 1 := by
      apply Subtype.ext
      change (θ i ^ m) ^ (p ^ a) = 1
      rw [← pow_mul]
      obtain ⟨b,hb⟩ := kill
      rw [hb, pow_mul, M.upper_pow_level, one_pow]
    rw [z, map_one]
  have hx : f.mapMatrix X = 1 := by
    ext i j
    by_cases h : i = j <;> simp [X, Matrix.one_apply, h, red]
  by_contra hd
  have comm : X * A = A * X := by
    refine commute_of_braid_of_reduction f A X (by rw [map_pow]; exact pow_ne_zero _ hd) ha hx ?_
    apply inj
    simp only [map_mul, map_pow, sm]
    refine M.scaled_braid e (D : ℂ) _ _ _ (fun _ _ => rfl) ?_ ?_
    · simpa only [map_pow, sm, map_one] using congrArg ι.mapMatrix ha
    · ext i j
      by_cases h : i = j <;> simp [X, h, ι, t]
  apply nonzero
  apply exactLevel
  intro i
  have b := congrArg (fun B => ι (B i u)) comm
  simp only [X, Matrix.diagonal_mul, Matrix.mul_diagonal, map_mul] at b
  change θ i ^ m * ((D : ℂ) * S u i) = (D : ℂ) * S u i * θ u ^ m at b
  rw [vac, one_pow, mul_comm ((D : ℂ) * S u i)] at b
  exact mul_right_cancel₀ (mul_ne_zero dn (full i)) b

end CatLib.CongruenceProjection
