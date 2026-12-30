/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 07:01:28 +08:00
-/
import integrations.gln.DivisorCenters
import AnabelianGeometry.Foundations.Valuations.DecompositionGroup.ResidueAlgebraic
import AnabelianGeometry.Foundations.GaloisRepresentations.Equidistribution.WeightZeroSystems

/-! # A valuation over a rational point of the generic fiber

The base valuation is trivial. At a principal, rational center the
residue field upstairs is exactly the algebraic closure of the
function field of the base, via the specified embedding.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open PadicSections PadicSections.G PadicSections.G.FunctionFieldLanglands
open IsLocalRing SpecializationValuationComparison
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open scoped Classical
open HE LocalSystemEquidistribution
set_option synthInstance.maxHeartbeats 280000
namespace Relative
open Valuations
attribute [local instance 1800] UniqueFactorizationMonoid.instIsIntegrallyClosed
variable {A B : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
local notation "L₀" => FractionFieldClosure A
local notation "Ω" => FractionFieldClosure B

theorem center (P : Ideal B) [P.IsPrime] :
    ∃ (W : ValuationSubring (FractionFieldClosure B)) (h : ∀ r : B, algebraMap B _ r ∈ W),
      RingHom.ker (reduce W h) = P := by
  let D := Localization.AtPrime P
  have inj : Function.Injective (algebraMap B Ω) := by
    rw [IsScalarTower.algebraMap_eq B (FractionRing B) Ω]
    exact (algebraMap (FractionRing B) Ω).injective.comp (IsFractionRing.injective B _)
  have ok (s : P.primeCompl) : IsUnit (algebraMap B Ω s.val) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ inj).mpr
      (fun m => s.property (m.symm ▸ P.zero_mem)))
  let f : D →+* Ω := IsLocalization.lift ok
  have ef (r : B) : f (algebraMap B D r) = algebraMap B Ω r := IsLocalization.lift_eq ok _
  obtain ⟨W,u,l⟩ := IsLocalRing.exists_factor_valuationRing f
  let v : D →+* W := f.codRestrict W u
  have : IsLocalHom v := l
  have h (r : B) : algebraMap B Ω r ∈ W := ef r ▸ (v (algebraMap B D r)).property
  refine ⟨W,h,?_⟩
  ext r
  have eq : reduce W h r = residue W (v (algebraMap B D r)) :=
    congrArg (residue W) (Subtype.ext (ef r).symm)
  rw [RingHom.mem_ker,eq,residue_eq_zero_iff,← IsLocalization.AtPrime.to_map_mem_maximal_iff D P]
  exact not_iff_not.mpr (isUnit_map_iff v _)

theorem residue_surjective {K F : Type} [Field K] [Field F] [IsAlgClosed F]
    (W : ValuationSubring (Cl K)) (i : F →+* ResidueField W)
    (h : ∀ (x : K) (hx : algebraMap K (Cl K) x ∈ W),
      residue W ⟨_,hx⟩ ∈ i.range) : Function.Surjective i := by
  let j := ResidueField.map (FamCut.BelowInclusion W)
  have sub : j.range ≤ i.range := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,rfl⟩ := IsLocalRing.residue_surjective x
    exact h y.val y.property
  let u : F ≃+* i.range := RingEquiv.ofBijective i.rangeRestrict
    ⟨fun _ _ e => i.injective (congrArg Subtype.val e),i.rangeRestrict_surjective⟩
  let t : ResidueField (below W) →+* F :=
    u.symm.toRingHom.comp
      (j.codRestrict i.range fun x => sub ⟨x,rfl⟩)
  have et : i.comp t = j := by
    ext x
    exact congrArg Subtype.val (u.apply_symm_apply
      (⟨j x,sub ⟨x,rfl⟩⟩ : i.range))
  intro x
  obtain ⟨y,rfl⟩ := IsLocalRing.residue_surjective x
  obtain ⟨P,n,m⟩ := FamCut.residue_algebraic_over_residueField_below W y.property
  let := i.toAlgebra
  have a : IsAlgebraic F (residue W y) := by
    refine ⟨P.map t,(Polynomial.map_ne_zero_iff t.injective).mpr n,?_⟩
    rw [Polynomial.aeval_def,Polynomial.eval₂_map]
    change P.eval₂ (i.comp t) _ = 0
    rw [et]
    exact m
  exact a.isIntegral.mem_range_algebraMap_of_minpoly_splits (K := F) (IsAlgClosed.splits _)

variable [Algebra A B] (e : FractionFieldClosure A →+* FractionFieldClosure B)
    (he : ∀ x : A, e (algebraMap A _ x) = algebraMap B _ (algebraMap A B x))
    (W : ValuationSubring (FractionFieldClosure B))

def specialize (m : W.comap e = ⊤) : L₀ →+* ResidueField W :=
  (residue W).comp (e.codRestrict W (fun x => show x ∈ W.comap e by rw [m]; trivial))

include he in
theorem constant_valuation (h : ∀ r : B, algebraMap B _ r ∈ W)
    (nonzero : ∀ r : A, r ≠ 0 → reduce W h (algebraMap A B r) ≠ 0) : W.comap e = ⊤ := by
  refine SpecializationValuationComparison.inc (L := FractionRing A) _ _ le_top
    (fun z => ⟨fun _ => trivial,fun _ => ?_⟩)
  obtain ⟨u,v,hv,rfl⟩ := IsFractionRing.div_surjective (A := A) z
  change e (algebraMap (FractionRing A) L₀ _) ∈ W
  rw [map_div₀,← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply,
    map_div₀,he,he,div_eq_mul_inv]
  refine mul_mem (h _) ?_
  by_contra m
  exact nonzero v (nonZeroDivisors.ne_zero hv) ((reduce_zero _ _ _).mpr
    ((SpecializationValuationComparison.lt_iff _ _).mpr (.inr m)))

/-- The residue map on the original fraction field factors through
the fraction field of the horizontal coordinates. -/
def Rational (m : W.comap e = ⊤) : Prop :=
  ∀ (x : FractionRing B) (hx : algebraMap (FractionRing B) Ω x ∈ W),
    ∃ y : FractionRing A, residue W ⟨_,hx⟩ = specialize e W m (algebraMap _ _ y)

omit [Algebra A B] in
theorem Rational.surjective {e : FractionFieldClosure A →+* FractionFieldClosure B}
    {W : ValuationSubring (FractionFieldClosure B)} {m : W.comap e = ⊤}
    (r : Rational e W m) : Function.Surjective (specialize e W m) := by
  apply residue_surjective
  intro x hx
  obtain ⟨y,h⟩ := r x hx
  exact ⟨_,h.symm⟩

include he in
theorem rational [UniqueFactorizationMonoid B] (f : B →+* A)
    (hf : ∀ x, f (algebraMap A B x) = x) (pr : (RingHom.ker f).IsPrincipal)
    {b : B} (nb : f b ≠ 0) :
    ∃ (W : ValuationSubring Ω) (m : W.comap e = ⊤),
      IsValuationCenteredAtZeroLocus b W ∧ Rational e W m := by
  have := RingHom.ker_isPrime f
  obtain ⟨W,h,eq⟩ := center (RingHom.ker f)
  have unit (r : B) : reduce W h r = 0 ↔ f r = 0 := by
    rw [← RingHom.mem_ker,eq,RingHom.mem_ker]
  have m := constant_valuation e he W h (fun r n t => n ((hf r).symm.trans ((unit _).mp t)))
  refine ⟨W,m,⟨h,(SpecializationValuationComparison.eq_iff _ _).mpr
    ⟨h _,fun t => nb ((unit _).mp ((reduce_zero _ _ _).mpr t))⟩⟩,?_⟩
  have red (r : B) : reduce W h r = specialize e W m (algebraMap A _ (f r)) := by
    have eq : reduce W h r = reduce W h (algebraMap A B (f r)) := by
      rw [← sub_eq_zero,← map_sub,unit,map_sub,hf,sub_self]
    rw [eq]
    exact congrArg (residue W) (Subtype.ext (he _).symm)
  intro x hx
  obtain ⟨a,d,hd,rfl⟩ := IsFractionRing.div_surjective (A := B) x
  have inj : Function.Injective (algebraMap B Ω) := by
    rw [IsScalarTower.algebraMap_eq B (FractionRing B) Ω]
    exact (algebraMap (FractionRing B) Ω).injective.comp (IsFractionRing.injective B _)
  have p : (RingHom.ker (reduce W h)).IsPrincipal := eq.symm ▸ pr
  obtain ⟨u,v,n,uv⟩ := denominator W h _ rfl p ⟨_,hx⟩ a d (nonZeroDivisors.ne_zero hd)
    (by
      dsimp only
      rw [map_div₀,← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply,
        div_mul_cancel₀ _ ((map_ne_zero_iff _ inj).mpr (nonZeroDivisors.ne_zero hd))]) inj
  refine ⟨algebraMap A _ (f u) / algebraMap A _ (f v),?_⟩
  conv_rhs => rw [map_div₀,← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply,
    map_div₀,← red,← red]
  rw [eq_div_iff n]
  exact uv

end Relative
end CatLib.Frobenius.Gln
