/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 06:17:24 +08:00
-/
import integrations.gln.DivisorFrobenius
import AnabelianGeometry.Foundations.FundamentalGroups.BranchLocusPurity.KummerCover

/-! # Divisorial detection of Kummer extensions

Adapt the ramification argument in gln's
`FundamentalGroups/BranchLocusPurity/DivisorialInertia.lean`
(Apache 2.0) to retain the center on the base. The distinction
matters for a refinement with finite residue.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open PadicSections PadicSections.G PadicSections.G.FunctionFieldLanglands
open IsLocalRing SpecializationValuationComparison
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open scoped Classical
namespace Valuations
open HE SpecializationValuationComparison LocalSystemEquidistribution
open PurityRamificationValuation
set_option synthInstance.maxHeartbeats 300000

variable {D Ω : Type} [CommRing D] [IsDomain D] [WfDvdMonoid D]
    [Field Ω] [IsAlgClosed Ω] [Algebra D Ω] [FaithfulSMul D Ω] [Algebra.IsAlgebraic D Ω]

theorem prime_ramification {ℓ : ℕ} (hl : ℓ.Prime) (π w : D) (j : ℕ)
    (pr : Prime π) (nd : ¬π ∣ w) (ne : ¬ℓ ∣ j) (y : Ω)
    (hy : y^ℓ = algebraMap D Ω (π^j * w)) (σ : Ω ≃ₐ[D] Ω) :
    ∃ (W : ValuationSubring Ω) (g : Ω ≃ₐ[D] Ω), g y = σ y ∧
      (∀ a : D, algebraMap D Ω a ∈ W) ∧
      (∀ a : D, W.valuation (algebraMap D Ω a) < 1 ↔ π ∣ a) ∧
      (∀ a, g a ∈ W ↔ a ∈ W) ∧ ∀ a ∈ W, W.valuation (g a - a) < 1 := by
  let := FractionRing.liftAlgebra D Ω
  have := FractionRing.isScalarTower_liftAlgebra D Ω
  let F := FractionRing D
  have : Algebra.IsAlgebraic F Ω := Algebra.IsAlgebraic.extendScalars (IsFractionRing.injective D _)
  have : IsAlgClosure F Ω := ⟨inferInstance,inferInstance⟩
  obtain ⟨V,m,u,v,h⟩ := val (F := F) π pr
  obtain ⟨W,t⟩ := ext_ex (algebraMap F Ω) V
  have pv : 0 < V.valuation (algebraMap D F π) := by
    rw [pos_iff_ne_zero,Valuation.ne_zero_iff]
    exact (map_ne_zero_iff _ (IsFractionRing.injective D F)).mpr pr.ne_zero
  have nz : y ≠ 0 := by
    rintro rfl
    rw [zero_pow hl.ne_zero,eq_comm,map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective D Ω)] at hy
    exact mul_ne_zero (pow_ne_zero _ pr.ne_zero) (by rintro rfl; simp at nd) hy
  rw [IsScalarTower.algebraMap_apply D F Ω] at hy
  have sep (c : F) (i : ℕ) (hi : 0 < i) (lt : i < ℓ) :
      W.valuation (y ^ i) ≠ W.valuation (algebraMap F Ω c) := by
    intro eq
    have c0 : c ≠ 0 := by rintro rfl; simp [nz] at eq
    obtain ⟨a,ha⟩ := h c c0
    have e : W.valuation (algebraMap F Ω
        (algebraMap D F (π ^ j * w) ^ i / c ^ ℓ)) = 1 := by
      rw [map_div₀,map_pow,map_pow,← hy,map_div₀,map_pow _ (algebraMap F Ω c),← eq,
        ← map_pow,← pow_mul,← pow_mul,mul_comm,div_self (by simp [nz])]
    rw [SpecializationValuationComparison.eq_of _ t,map_div₀,div_eq_one_iff_eq (by simp [c0])] at e
    simp only [map_mul,map_pow,u w nd,ha,mul_one] at e
    simp only [← zpow_natCast,← zpow_mul] at e
    have d : (ℓ : ℤ) ∣ (j * i : ℕ) :=
      ⟨a,by rw [mul_comm (ℓ : ℤ),← (zpow_right_inj₀ pv v.ne).mp e]; simp⟩
    exact ((Nat.Prime.dvd_mul hl).mp (Int.natCast_dvd_natCast.mp d)).elim
      ne (Nat.not_dvd_of_pos_of_lt hi lt)
  obtain ⟨g,act,a,b⟩ := ram W ℓ hl.pos y nz _ hy sep
    (AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) fun x => by
      obtain ⟨r,s,-,rfl⟩ := IsFractionRing.div_surjective (A := D) x
      simp [← IsScalarTower.algebraMap_apply])
  refine ⟨W,g.restrictScalars D,act,fun r => ?_,fun r => ?_,a,b⟩
  · rw [IsScalarTower.algebraMap_apply D F Ω,t]
    exact m _
  rw [IsScalarTower.algebraMap_apply D F Ω,SpecializationValuationComparison.lt_of _ t]
  refine ⟨fun e => Classical.byContradiction fun n => e.ne (u r n),?_⟩
  rintro ⟨x,rfl⟩
  rw [map_mul,map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le
    ((V.valuation_le_one_iff _).mpr (m x))) v

variable {R : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [Algebra R D] [Module.Flat R D] [Algebra D (FractionFieldClosure R)]
    [IsScalarTower R D (FractionFieldClosure R)] [Algebra.IsAlgebraic D (FractionFieldClosure R)]
    [FaithfulSMul D (FractionFieldClosure R)]

/-- A ramified Kummer character in a flat local chart detects
inertia centered at a principal ideal of the base. -/
theorem prime_moves {ℓ : ℕ} (hl : ℓ.Prime) {d : R} (unit : IsUnit (algebraMap R D d))
    (π w : D) (j : ℕ) (pr : Prime π) (nd : ¬π ∣ w) (ne : ¬ℓ ∣ j)
    (y : FractionFieldClosure R) (hy : y^ℓ = algebraMap D _ (π^j * w))
    (σ : FractionFieldClosure R ≃ₐ[D] FractionFieldClosure R) :
    ∃ (g : FractionFieldGaloisGroup R) (u : FractionFieldClosure R ≃ₐ[D] FractionFieldClosure R),
      Divisor d g ∧ (∀ x, g x = u x) ∧ u y = σ y := by
  obtain ⟨W,u,eq,m,c,a,b⟩ := prime_ramification hl π w j pr nd ne y hy σ
  let g : FractionFieldGaloisGroup R :=
    AlgEquiv.ofRingEquiv (f := u.toRingEquiv) fun x => by
      obtain ⟨r,s,-,rfl⟩ := IsFractionRing.div_surjective (A := R) x
      simp only [AlgEquiv.coe_toRingEquiv,map_div₀,
        ← IsScalarTower.algebraMap_apply R (FractionRing R) (FractionFieldClosure R),
        IsScalarTower.algebraMap_apply R D (FractionFieldClosure R),u.commutes]
  have h (r : R) : algebraMap R (FractionFieldClosure R) r ∈ W := by
    rw [IsScalarTower.algebraMap_apply R D _]
    exact m _
  have e (r : R) : reduce W h r = 0 ↔ π ∣ algebraMap R D r := by
    rw [reduce_zero,IsScalarTower.algebraMap_apply R D _,c]
  refine ⟨g,u,⟨W,h,fun he => pr.not_isUnit (isUnit_of_dvd_unit ((e d).mp he) unit),?_,a,b⟩,
    fun _ => rfl,eq⟩
  have inj : Function.Injective (algebraMap R D) := by
    intro x z hx
    apply SpecializationOpenStabilizer.inj (A := R)
    rw [IsScalarTower.algebraMap_apply R D _,IsScalarTower.algebraMap_apply R D _ z,hx]
  have id : RingHom.ker (reduce W h) = (Ideal.span {π}).under R := by
    ext r
    rw [RingHom.mem_ker,Ideal.mem_under,Ideal.mem_span_singleton,e]
  rw [id]
  exact principal_below R inj pr

end Valuations
end CatLib.Frobenius.Gln
