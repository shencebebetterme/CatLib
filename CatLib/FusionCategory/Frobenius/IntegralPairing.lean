/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 13:20:06 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrbitEtale
public import CatLib.FusionCategory.Frobenius.GeometricLifts
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! # Division of a scaled idempotent by the trace pairing -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace FreeAction

variable {A B G J : Type} [CommRing A] [CommRing B] [Algebra A B] [Group G]
    [MulSemiringAction G B] [Fintype J] {a b : J → B}
    [IsDomain A] [IsIntegrallyClosed A]

omit [IsIntegrallyClosed A] in
theorem lift_generic [Algebra.IsIntegral A B] [FaithfulSMul A B] {K : Type} [Field K]
    [IsAlgClosed K] [Algebra A K] [Module.IsTorsionFree A K] :
    Nonempty (B →ₐ[A] K) := by
  obtain ⟨Q,_,_,e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (⊥ : Ideal A) (⊥ : Ideal B)
    (by simp [← RingHom.ker_eq_comap_bot])
  have : Module.IsTorsionFree A (B ⧸ Q) := by
    apply Module.isTorsionFree_iff_algebraMap_injective.mpr
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    exact (show x ∈ (⊥ : Ideal A) from e ▸
      (show x ∈ Q.under A from (show algebraMap A B x ∈ Q from Ideal.Quotient.eq_zero_iff_mem.mp hx)))
  exact ⟨(IsAlgClosed.lift (R := A) (M := K) (S := B ⧸ Q)).comp (Ideal.Quotient.mkₐ A Q)⟩

variable [Fintype G] [IsGaloisGroup G A B] [FaithfulSMul A B]
    {F K : Type} [Field F] [Field K] [Algebra A F] [IsFractionRing A F]
    [Algebra F K] [Algebra A K] [IsScalarTower A F K]

include F
omit [IsDomain A] in
theorem divides {c t : A} (ne : c ≠ 0)
    (h : IsIntegral A (algebraMap A K t / algebraMap A K c)) : c ∣ t := by
  let x := algebraMap A F t / algebraMap A F c
  have hx : IsIntegral A x := by
    apply (isIntegral_algebraMap_iff (B := K)).mp
    unfold x
    rwa [map_div₀,← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply]
  obtain ⟨u,e⟩ := IsIntegrallyClosed.isIntegral_iff.mp hx
  refine ⟨u,IsFractionRing.injective A F ?_⟩
  rw [map_mul,e,mul_div_cancel₀ _ (map_ne_zero_iff _ (IsFractionRing.injective A F) |>.mpr ne)]

omit [IsDomain A] in
theorem trace_divides (φ : B →ₐ[A] K) {c : A} (ne : c ≠ 0)
    {d : B} (e : d*d = algebraMap A B c*d) (u : B) : c ∣ tr A G (u*d) := by
  have := Algebra.IsInvariant.isIntegral A B G
  let α := algebraMap A K
  have nz : α c ≠ 0 := (map_ne_zero_iff _ (by
    unfold α
    rw [IsScalarTower.algebraMap_eq A F K]
    exact (algebraMap F K).injective.comp (IsFractionRing.injective A F))).mpr ne
  apply divides (F := F) (K := K) ne
  rw [← φ.commutes]
  change IsIntegral A (φ (algebraMap A B (pairing A G _)) / α c)
  rw [pairing_eq,map_sum,div_eq_mul_inv,Finset.sum_mul]
  apply IsIntegral.sum
  intro g _
  have eq := congrArg (fun x : B => φ (g • x)) e
  rw [smul_mul',smul_mul',smul_algebraMap,map_mul,map_mul,φ.commutes] at eq
  rw [smul_mul',map_mul,← div_eq_mul_inv]
  by_cases z : φ (g • d) = 0
  · rw [z,mul_zero,zero_div]; exact isIntegral_zero
  rw [mul_right_cancel₀ z eq,mul_div_cancel_right₀ _ nz]
  exact (Algebra.IsIntegral.isIntegral _).map φ

omit F in
theorem Pair.split (h : Pair G a b) {c : A} (ne : c ≠ 0)
    {d : B} (e : d*d = algebraMap A B c*d) : ∃ v : B, d = c • v := by
  let K := AlgebraicClosure (FractionRing A)
  have := Algebra.IsInvariant.isIntegral A B G
  have : Module.IsTorsionFree A K := Module.isTorsionFree_iff_algebraMap_injective.mpr (by
    rw [IsScalarTower.algebraMap_eq A (FractionRing A) K]
    exact (algebraMap (FractionRing A) K).injective.comp (IsFractionRing.injective A (FractionRing A)))
  obtain ⟨φ⟩ := lift_generic (A := A) (B := B) (K := K)
  choose t ht using fun i => trace_divides (G := G) (F := FractionRing A) φ ne e (b i)
  refine ⟨∑ i, t i • a i,?_⟩
  conv_lhs => rw [← h.dual (A := A) d]
  simp_rw [ht,Finset.smul_sum,mul_smul]

end FreeAction

end CatLib.Frobenius.External.Companion.Specialization
