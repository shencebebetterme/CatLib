/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 11:14:46 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.ClosedPointTest

/-! # Bounding the eigenvalues of a determinant-one transport

Evaluating conjugation on rank-one operators with prescribed image in
an eigenline gives the product of the eigenvalue with the inverse
transport. Its determinant bounds a fixed power of the eigenvalue.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Module IsLocalRing Filter Topology
variable {G R K D : Type} [TopologicalSpace G] [CommRing R] [IsLocalRing R]
    [Field K] [Algebra R K] [Fintype D] [DecidableEq D]
variable [Group G] {L : MRep G D R} {ι : R →+* K}
    {V : Type} [AddCommGroup V] [Module K V] {ρ : Representation K G V}
variable [FiniteDimensional K V] [IsAlgClosed K]

omit [IsAlgClosed K] in
theorem integral_of_bounded_powers [IsNoetherianRing R] {f : ℕ → K}
    (u : Bounded R f) {x : K} (h : ∀ i : ℕ, f i = x^i) : IsIntegral R x := by
  obtain ⟨M,a,b,_⟩ := u
  have le : (Algebra.adjoin R {x}).toSubmodule ≤ M := by
    rw [Algebra.adjoin_eq_span,← Submonoid.powers_eq_closure,Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    change x^i ∈ M
    rw [← h]; exact b _
  have := isNoetherian_of_fg_of_noetherian _ a
  exact isIntegral_of_submodule_noetherian _ (isNoetherian_of_injective
    (Submodule.inclusion le) (Submodule.inclusion_injective _)) x
    (Algebra.subset_adjoin (mem_singleton x))

theorem Coefficients.integral_eigenvalue [IsNoetherianRing R]
    (t : Adic L) (c : Coefficients (scalar (algebraMap R K) L) ρ)
    (s : ρ.IsIrreducible) {T : (End K V)ˣ} (d : LinearMap.det T.val = 1)
    (a : ℕ → G → G) (h : ∀ i : ℕ, ActsAt a ρ i (T^i))
    {x : K} (hx : T.val.HasEigenvalue x) : IsIntegral R x := by
  obtain ⟨v,hv⟩ := hx.exists_hasEigenvector
  obtain ⟨f,hf⟩ := Projective.exists_dual_eq_one K hv.2
  have nv : Nontrivial V := ⟨v,0,hv.2⟩
  let b := finBasis K V
  let I := Fin (finrank K V)
  let p (j : I) : End K V →ₗ[K] K := f.comp (LinearMap.applyₗ (b j))
  choose w u r using fun i j : I =>
    c.conjugated t s (a := a) (fun _ => continuous_of_discreteTopology)
      ((b.coord i).smulRight v) (p j)
  let B (n : ℕ) : Matrix I I K := Matrix.of fun i j => w i j n
  have hb := Bounded.matrix_det (A := B) u
  apply IsIntegral.of_pow (finrank_pos (R := K) (M := V))
  refine integral_of_bounded_powers hb (fun n => ?_)
  have pow : (T^n).val v = x^n • v := by
    rw [Units.val_pow_eq_pow_val,hv.pow_apply]
  have z : B n = (x^n) • LinearMap.toMatrix b b ((T^n)⁻¹).val := by
    ext i j
    change w i j n = _
    rw [r i j n _ (h n),Matrix.smul_apply,LinearMap.toMatrix_apply]
    change f (((T^n).val * _ * _) (b j)) = _
    rw [Module.End.mul_apply,Module.End.mul_apply,LinearMap.smulRight_apply,
      map_smul,pow,map_smul,map_smul,hf,smul_eq_mul,smul_eq_mul,mul_one,mul_comm]
    rfl
  have dt : LinearMap.det ((T^n)⁻¹).val = 1 := by
    have a : LinearMap.det (T^n).val = 1 := by rw [Units.val_pow_eq_pow_val,map_pow,d,one_pow]
    rw [← one_mul (LinearMap.det _),← a,← map_mul,Units.mul_inv,map_one,a]
  change (B n).det = _
  rw [z,Matrix.det_smul,Fintype.card_fin,LinearMap.det_toMatrix,dt,mul_one,pow_right_comm]

end CatLib.Frobenius.Deformation
