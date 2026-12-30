/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 06:19:16 +08:00
-/
import integrations.gln.DivisorialKummer
import AnabelianGeometry.Foundations.FundamentalGroups.BranchLocusPurity.Localization
import AnabelianGeometry.Foundations.FundamentalGroups.BranchLocusPurity.KummerExtension
import AnabelianGeometry.Foundations.Algebra.SmoothFactoriality.Main

/-! # Point inertia in a Kummer extension

Use the smooth factoriality theorem and the local ring of gln's
`BranchLocusPurity/Localization`. In the local factorization it
suffices to show that a root of a unit is fixed by point inertia.
A remaining prime factor detects a divisor on the original chart.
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

variable {k R C D Ω : Type} [Field k] [IsAlgClosed k] [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [CommRing C] [IsDomain C] [Algebra k C]
    [Algebra.Smooth k C] [Algebra R C] [Module.Flat R C]
    [Algebra C (FractionFieldClosure R)] [IsScalarTower R C (FractionFieldClosure R)]
    [Algebra.IsAlgebraic C (FractionFieldClosure R)] [FaithfulSMul C (FractionFieldClosure R)]
    [CommRing D] [IsDomain D] [Field Ω] [Algebra D Ω] {ℓ : ℕ}

omit [IsDomain D] in
private theorem fix_unit (S : Subring Ω) (hS : ∀ x, x^ℓ ∈ S → x ∈ S)
    (mem : ∀ x : D, algebraMap D Ω x ∈ S) (g : Ω ≃ₐ[D] Ω)
    (fix : ∀ x ∈ S, x⁻¹ ∈ S → g (x^ℓ) = x^ℓ → g x = x)
    {u b : D} (unit : IsUnit u) {y : Ω} (nz : y ≠ 0)
    (e : y^ℓ = algebraMap D Ω (u*b^ℓ)) (hl : 0 < ℓ) : g y = y := by
  rw [map_mul,map_pow] at e
  have n : algebraMap D Ω b ≠ 0 := by
    intro m
    exact pow_ne_zero ℓ nz (by rw [e,m,zero_pow hl.ne',mul_zero])
  have eq : (y / algebraMap D Ω b)^ℓ = algebraMap D Ω u := by
    rw [div_pow,e,mul_div_cancel_right₀ _ (pow_ne_zero _ n)]
  have t := fix (y / algebraMap D Ω b) (hS _ (eq ▸ mem u)) (hS _ (by
    obtain ⟨v,hv⟩ := unit.exists_right_inv
    have q : algebraMap D Ω v = (algebraMap D Ω u)⁻¹ :=
      eq_inv_of_mul_eq_one_right (by rw [← map_mul,hv,map_one])
    rw [inv_pow,eq,← q]
    exact mem v)) (by rw [eq,g.commutes])
  rwa [map_div₀,g.commutes,div_left_inj' n] at t

theorem point_divisor (k : Type) [Field k] [IsAlgClosed k] [Algebra k C] [Algebra.Smooth k C]
    (hl : ℓ.Prime) (d : R) (S : Subring (FractionFieldClosure R)) [IsLocalRing S]
    (hS : ∀ x, x^ℓ ∈ S → x ∈ S)
    (mem : ∀ x : C, algebraMap C (FractionFieldClosure R) x ∈ S)
    (unit : (algebraMap R (FractionFieldClosure R) d)⁻¹ ∈ S) (dn : d ≠ 0)
    (g : FractionFieldClosure R ≃ₐ[C] FractionFieldClosure R)
    (fix : ∀ x ∈ S, x⁻¹ ∈ S → g (x^ℓ) = x^ℓ → g x = x)
    (y : FractionFieldClosure R) (f : C)
    (hy : y^ℓ = algebraMap C _ f) (moves : g y ≠ y) :
    ∃ (a : FractionFieldGaloisGroup R) (u : FractionFieldClosure R ≃ₐ[C] FractionFieldClosure R),
      Divisor d a ∧ (∀ x, a x = u x) ∧ u y ≠ y := by
  let j := (algebraMap C _).codRestrict S mem
  let m := (maximalIdeal S).comap j
  let D := Localization.AtPrime m
  have := PurityFactorialStep.ufd smooth_factoriality_holds k C m
  have units (s : m.primeCompl) : IsUnit (j s) := notMem_maximalIdeal.mp s.property
  let b : D →+* S := IsLocalization.lift units
  let ψ := S.subtype.comp b
  let := ψ.toAlgebra
  have sq : IsScalarTower C D (FractionFieldClosure R) := .of_algebraMap_eq fun c =>
    (congrArg Subtype.val (IsLocalization.lift_eq units c)).symm
  have : IsScalarTower R D (FractionFieldClosure R) := .to₁₃₄ R C D _
  have inj := IsLocalization.injective D m.primeCompl_le_nonZeroDivisors
  have : FaithfulSMul D (FractionFieldClosure R) := by
    apply (faithfulSMul_iff_algebraMap_injective _ _).mpr
    have t : Function.Injective j := fun x x' h =>
      FaithfulSMul.algebraMap_injective C _ (congrArg Subtype.val h)
    exact Subtype.val_injective.comp ((IsLocalization.lift_injective_iff units).mpr
      (fun x z => inj.eq_iff.trans t.eq_iff.symm))
  have : Algebra.IsAlgebraic D (FractionFieldClosure R) := Algebra.IsAlgebraic.extendScalars inj
  have : Module.Flat R D := Module.Flat.trans R C D
  have ud : IsUnit (algebraMap R D d) := by
    rw [IsScalarTower.algebraMap_apply R C D,IsLocalization.AtPrime.isUnit_to_map_iff D m]
    apply notMem_maximalIdeal.mpr
    exact .of_mul_eq_one ⟨_,unit⟩ (Subtype.ext (by
      change algebraMap C (FractionFieldClosure R) (algebraMap R C d) * _ = _
      rw [← IsScalarTower.algebraMap_apply]
      exact mul_inv_cancel₀ ((map_ne_zero_iff _ SpecializationOpenStabilizer.inj).mpr dn)))
  let σ : FractionFieldClosure R ≃ₐ[D] FractionFieldClosure R :=
    AlgEquiv.ofRingEquiv (f := g.toRingEquiv) fun x => by
      obtain ⟨⟨r,s⟩,e⟩ := IsLocalization.surj m.primeCompl x
      have q := congrArg (algebraMap D (FractionFieldClosure R)) e
      rw [map_mul,← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply] at q
      have v := congrArg g q
      rw [map_mul,g.commutes,g.commutes,← q] at v
      exact mul_right_cancel₀ ((units s).map S.subtype).ne_zero v
  have nz : y ≠ 0 := by rintro rfl; simp at moves
  rw [IsScalarTower.algebraMap_apply C D _] at hy
  have nf : algebraMap C D f ≠ 0 := fun t =>
    pow_ne_zero ℓ nz (by rw [hy,t,map_zero])
  rcases PurityFactorialStep.split ℓ _ nf with ⟨u,h,hu,e⟩ | ⟨π,w,i,p,n,l,e⟩
  · rw [e] at hy
    exact (moves (fix_unit S hS (fun z : D => (b z).property) σ fix hu nz hy hl.pos)).elim
  rw [e] at hy
  obtain ⟨a,u,v,t,e⟩ := prime_moves hl ud π w i p n l y hy σ
  exact ⟨a,u.restrictScalars C,v,t,fun h => moves (e.symm.trans h)⟩

end Valuations
end CatLib.Frobenius.Gln
