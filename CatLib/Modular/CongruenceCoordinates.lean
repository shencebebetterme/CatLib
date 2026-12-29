/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 20:52:48 +08:00
-/
module

public import CatLib.NumberTheory.CongruenceProjection.Support
public import CatLib.NumberTheory.CongruenceProjection.Product
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Fourier sums over twist-fixed rows and columns of a congruence representation -/

@[expose] public section
noncomputable section
namespace CatLib.CongruenceProjection
open scoped MatrixGroups InnerProductSpace BigOperators Classical
variable {N : ℕ} [NeZero N] {L : Type*} [Fintype L]
local notation "V" => EuclideanSpace ℂ L
local notation "R" => ZMod N

/-- The vector of the distinguished orthonormal basis indexed by `i`. -/
def basisVector (i : L) : V := by classical exact EuclideanSpace.single i 1

/-- The matrix of a linear isometry, with `M i j = (f eⱼ) i`. -/
def coordinateMatrix : (V ≃ₗᵢ[ℂ] V) →* Matrix L L ℂ where
  toFun f := LinearMap.toMatrixAlgEquiv (EuclideanSpace.basisFun L ℂ).toBasis f.toLinearEquiv.toLinearMap
  map_one' := LinearMap.toMatrixAlgEquiv_id _
  map_mul' _ _ := LinearMap.toMatrixAlgEquiv_comp _ _ _

theorem coordinateMatrix_apply (f : V ≃ₗᵢ[ℂ] V) (i j : L) :
    coordinateMatrix f i j = f (basisVector j) i := by
  change LinearMap.toMatrixAlgEquiv (EuclideanSpace.basisFun L ℂ).toBasis f.toLinearEquiv.toLinearMap i j = _
  rw [LinearMap.toMatrixAlgEquiv_apply,OrthonormalBasis.coe_toBasis_repr_apply]
  simp [basisVector]

/-- Matrix compatibility with the level-`N` congruence representation.
`S i j` is the coordinate at `j` of the rotated basis vector at `i`. -/
structure CongruenceMatrices (θ : L → ℂ) (S : L → L → ℂ) where
  action : SL(2,R) →* (V ≃ₗᵢ[ℂ] V)
  upper_coord (v : V) (j : L) : action (upper 1) v j = θ j * v j
  inversion_coord (i j : L) : action (inversion R) (basisVector i) j = S i j

variable {θ : L → ℂ} {S : L → L → ℂ} (M : CongruenceMatrices (N := N) θ S)

omit [NeZero N] in
theorem upper_coord_pow (n : ℕ) (w : V) (j : L) :
    M.action (upper (n:R)) w j = θ j^n * w j := by
  have gen : upper (n:R) = (upper (1:R))^n := by rw [upper_pow,one_mul]
  rw [gen,map_pow]
  clear gen
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',LinearIsometryEquiv.coe_mul,Function.comp_apply,M.upper_coord,ih,pow_succ',mul_assoc]

omit [NeZero N] in
include M in
/-- The level of a congruence representation is a common period of every
upper-generator eigenvalue in the simple basis. -/
theorem CongruenceMatrices.upper_pow_level (j : L) : θ j^N=1 := by
  classical
  have h := upper_coord_pow M N (basisVector j) j
  simpa [ZMod.natCast_self,upper_zero,basisVector] using h.symm

private theorem projected_coordinate (k : ℕ) (w : V) (j : L) (fixed : θ j ^ k = 1) :
    unipotentProjection M.action k w j = w j := by
  have term (t : R) : M.action (upper ((k:R)*t)) w j = w j := by
    rw [← ZMod.natCast_zmod_val t,← Nat.cast_mul,upper_coord_pow M,pow_mul,fixed,one_pow,one_mul]
  change EuclideanSpace.projₗ j ((N:ℂ)⁻¹ • ∑ t : R, M.action (upper ((k:R)*t)) w) = _
  rw [map_smul,map_sum]
  change (N:ℂ)⁻¹ * (∑ t : R, M.action (upper ((k:R)*t)) w j) = _
  simp [term,ZMod.card,NeZero.ne N]

theorem norm_sq_orbit {I : Type*} [Fintype I] (X : I ↪ L) (a : I → ℂ)
    (unit : ∀ i, ‖a i‖=1) : ‖∑ i, a i • basisVector (X i)‖^2 = (Fintype.card I:ℝ) := by
  classical
  have on : Orthonormal ℂ (fun i => basisVector (X i)) :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := L)).comp _ X.injective
  rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ, on.inner_sum]
  simp [Complex.conj_mul',unit]

/-- The upper parameter at an arbitrary residue. -/
theorem CongruenceMatrices.upper_param (t : R) (v : V) (j : L) :
    M.action (upper t) v j = θ j ^ t.val * v j := by
  simpa only [ZMod.natCast_zmod_val] using upper_coord_pow M t.val v j

omit [NeZero N] in
theorem CongruenceMatrices.upper_fixed_basis (k : ℕ) (i : L) (h : θ i^k=1) :
    M.action (upper (k:R)) (basisVector i) = basisVector i := by
  ext j
  rw [upper_coord_pow M]
  by_cases eq : i = j
  · subst j; rw [h,one_mul]
  · simp [basisVector,Ne.symm eq]

omit [NeZero N] in
/-- Character-weighted sums over a permutation orbit have the associated
diagonal type. -/
theorem CongruenceMatrices.orbit_upper_type {I : Type*} [Fintype I]
    (χ : DirichletCharacter ℂ N) (k : ℕ) (X : I ↪ L) (a : I → ℂ)
    (fixedX : ∀ i, θ (X i)^k=1)
    (diagonals : ∀ u : Rˣ, ∃ π : Equiv.Perm I,
      (∀ i, M.action (diagonal u) (basisVector (X i)) = basisVector (X (π i))) ∧
      ∀ i, a i = χ u * a (π i)) :
    UpperType M.action χ k (∑ i, a i • basisVector (X i)) := by
  let v := ∑ i, a i • basisVector (X i)
  have fixedBasis (i) := M.upper_fixed_basis k (X i) (fixedX i)
  have fixed : M.action (upper (k:R)) v = v := by simp [v,map_sum,map_smul,fixedBasis]
  have eigen (u : Rˣ) : M.action (diagonal u) v = χ u • v := by
    obtain ⟨π,move,coeff⟩ := diagonals u
    simp only [v,map_sum,map_smul,move,Finset.smul_sum]
    calc
      _ = ∑ i, χ u • (a (π i) • basisVector (X (π i))) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [smul_smul,← coeff]
      _ = _ := Equiv.sum_comp π (fun i => χ u • a i • basisVector (X i))
  exact ⟨fixed, eigen⟩

/-- Summing squared Fourier coordinates over any family of twist-fixed output
labels costs at most the conductor estimate times the number of input labels.
The diagonal group permutes the input labels with character weights `a`. -/
theorem conductor_bound_coordinates {I O : Type*} [Fintype I] [Fintype O]
    (χ : DirichletCharacter ℂ N) (k : ℕ) (X : I ↪ L) (Y : O ↪ L) (a : I → ℂ)
    (unit : ∀ i, ‖a i‖=1) (fixedX : ∀ i, θ (X i)^k=1) (fixedY : ∀ j, θ (Y j)^k=1)
    (diagonals : ∀ u : Rˣ, ∃ π : Equiv.Perm I,
      (∀ i, M.action (diagonal u) (basisVector (X i)) = basisVector (X (π i))) ∧
      ∀ i, a i = χ u * a (π i)) :
    ∑ j, ‖∑ i, a i * S (X i) (Y j)‖^2 ≤
      (Fintype.card I:ℝ) * ((χ.conductor.gcd (k^2):ℝ) / χ.conductor) := by
  classical
  let v := ∑ i, a i • basisVector (X i)
  have hv := M.orbit_upper_type χ k X a fixedX diagonals
  have bound := projected_norm_sq_le_mul M.action χ k v hv.fixed hv.eigen
  rw [show ‖v‖^2 = (Fintype.card I:ℝ) from norm_sq_orbit X a unit] at bound
  let w := unipotentProjection M.action k (M.action (inversion R) v)
  have coord j : w (Y j) = ∑ i, a i * S (X i) (Y j) := by
    dsimp only [w]
    rw [projected_coordinate M k _ _ (fixedY _)]
    change EuclideanSpace.projₗ (Y j) (M.action (inversion R) (∑ i, a i • basisVector (X i))) = _
    simp only [map_sum,map_smul]
    exact Finset.sum_congr rfl fun i _ => congrArg (a i * ·) (M.inversion_coord _ _)
  simp_rw [←coord]
  apply le_trans _ bound
  change _ ≤ ‖w‖^2
  rw [EuclideanSpace.norm_sq_eq]
  rw [← Finset.sum_map (s := Finset.univ) (e := Y) (f := fun j => ‖w j‖^2)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; positivity)

end CatLib.CongruenceProjection
