/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 07:35:06 +08:00
-/
import integrations.gln.ProjectionModel

/-! # Good reduction and the trace formula on a common base open

Adapted from constantterm/gln, Apache 2.0, see LICENSES/gln, file
AnabelianGeometry/Foundations/EtaleCohomology/Pushforward/RelativeCurve.lean.
Keep the lifted Galois elements so we can evaluate the actual
degree-zero and degree-one representations separately.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open PadicSections PadicSections.G PadicSections.G.FunctionFieldLanglands
open IsLocalRing SpecializationValuationComparison
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open scoped Classical
open HE LocalSystemEquidistribution FrobeniusDegreeDensity
open External.Companion
set_option synthInstance.maxHeartbeats 280000
namespace Relative
open Valuations SpecializationOpenStabilizer
attribute [local instance 1800] UniqueFactorizationMonoid.instIsIntegrallyClosed
open GenericValuationFilter SpecializationCoordinateChart SpecializationResidueSurjectivity
open SpecializationCocycleGluing PushforwardCyclotomicCharacter PushforwardCocycleRestriction
open PushforwardModel PushforwardGeometricGaloisGroup PushforwardInertiaCocycle
open PushforwardSpecialization PushforwardTraceFormula GenericPurity
variable {A B : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B]
local notation "L₀" => FractionFieldClosure A
local notation "Ω" => FractionFieldClosure B
local notation "Γ₀" => FractionFieldGaloisGroup A
local notation "Γ" => FractionFieldGaloisGroup B
variable {k : Type} [Field k] [Algebra k A] [Algebra k B] [IsScalarTower k A B]
    {ℓ : ℕ} [Fact ℓ.Prime]
local notation "k₀" => AlgebraicClosure k
local notation "E₀" => PadicAlgCl ℓ

namespace Projection
variable {P : Projection A B} {b : B} {R : LadicGaloisSystem ℓ B}
local notation "J₀" => ChartInertia b P.e ⊤ ⊤

structure GoodFiber (k : Type) [Field k] [Algebra k A] [Algebra k B]
    (P : Projection A B) (b : B) (R : LadicGaloisSystem ℓ B) (a : A) : Prop where
  nice : Nice k A a
  inertia : ∀ (O : ValuationSubring L₀) (g : Γ₀), IsClosedEquicharRankOneValuedField L₀ O →
    IsValuationCenteredAtZeroLocus a O → InertAt g O →
    ∃ y : Γ, P.q y = g ∧ R.ρ y = 1 ∧ ∀ c ∈ ContinuousRowCocycles R
      (ImageFixingElements P.e) (ChartInertia b P.e ⊤ ⊤), cj R y c = c
  trace : ∀ n, 1 ≤ n → ∀ u ∈ RationalPointsOfBasicOpen k (AlgebraicClosure k) a n,
    ∃ y : Γ, Frb u n (P.q y) ∧
      ∀ z, Represents R (ImageFixingElements P.e) (ChartInertia b P.e ⊤ ⊤) y z →
        ∑ᶠ w ∈ RationalFibrePoints b n u, R.tr n w = (Nat.card k : E₀)^n * z

theorem good_fiber (h : PushforwardHypotheses k (AlgebraicClosure k) b R P.e) :
    ∃ a, GoodFiber k P b R a := by
  have hb := h.1
  have hA := h.2.1
  have hB := h.2.2.1
  have hR := h.2.2.2.2.2.2
  have := hb.1
  have := hB.2.1
  have PA := pts_holds k k₀ ℓ A hb hA
  have eq (g : Γ₀) (y : Γ) (e : ∀ x, y (P.e x) = P.e (g x)) : P.q y = g :=
    AlgEquiv.ext fun x => P.e.injective ((P.act _ _).trans (e x))
  obtain ⟨a₀,n₀,spread⟩ := go h goodReductionSpreading_holds
    (specialization_of_goodReductionAtUnitConstants goodReductionSpreading_holds)
  obtain ⟨a,d,nice,smooth⟩ := PA.1 a₀ n₀
  refine ⟨a,nice,?_,?_⟩
  · intro O g rank cen i
    obtain ⟨x,rfl⟩ := d
    obtain ⟨w,T⟩ := spread O rank (centred_of_centred_mul cen).1
    obtain ⟨y,u,m⟩ := lift_in T P.extend g i
    exact ⟨y,eq _ _ m,unr hR T.gs.1 u,conj_cocycle_eq_of_inertAt h T y u⟩
  rintro n hn u ⟨hu,hr⟩
  by_cases alg : Algebra.IsAlgebraic k A
  · have := isAlgebraic_fractionField_closure (A := A)
    have : Algebra.IsAlgebraic k L₀ := Algebra.IsAlgebraic.trans k A L₀
    have field : IsField A := isField_of_isIntegral_of_isField' (Field.toIsField k)
    have all (x : L₀) : x ∈ LocalSystemEquidistribution.Ab A :=
      (Algebra.IsIntegral.isIntegral (R := k) x).tower_top
    obtain ⟨g,hg⟩ := (PA.2.2 a n nice u ⟨hu,hr⟩).1
    obtain ⟨y,e⟩ := P.extend g
    refine ⟨y,(eq _ _ e).symm ▸ hg,?_⟩
    rintro _ ⟨m,c,hi,hsp,M,hM,rfl⟩
    refine tm_holds₅ k k₀ ℓ A B b R P.e h field m c hi hsp n u y M hn (fun x => ?_) hM
    obtain ⟨ph,_,hph⟩ := hg
    let f := ph.comp ((RingHom.id _).codRestrict (LocalSystemEquidistribution.Ab A) all)
    rw [e,← map_pow]
    exact congrArg P.e (f.injective ((hph ⟨x,all x⟩ ⟨_,all _⟩ rfl).trans (map_pow f x _).symm))
  obtain ⟨O,ε,g,rank,p,stb,pow⟩ := arc_holds k k₀ ℓ A a n u hb nice smooth alg hn hu hr
  choose mem red using p
  let r := ε.toRingHom.comp (residue O)
  have zero (c) : r c = 0 ↔ O.valuation c.val < 1 := by
    rw [show r c = ε (residue O c) from rfl, _root_.map_eq_zero, residue_eq_zero_iff,
      ValuationSubring.valuation_lt_one_iff]
  have cen : IsValuationCenteredAtZeroLocus a O :=
    ⟨mem,(SpecializationValuationComparison.eq_iff _ _).mpr
      ⟨mem _,fun x => hu ((red _).symm.trans ((zero ⟨_,mem _⟩).mpr x))⟩⟩
  have sub : IsValuationCenteredAtZeroLocus a₀ O := by
    obtain ⟨x,rfl⟩ := d
    exact (centred_of_centred_mul cen).1
  obtain ⟨w,T⟩ := spread O rank sub
  obtain ⟨y,k₁,k₂⟩ := keep T P.extend g stb
  have reg (x : LocalSystemEquidistribution.Ab A) : x.val ∈ O := ab_mem mem x.property
  let ph := r.comp ((LocalSystemEquidistribution.Ab A).val.toRingHom.codRestrict O reg)
  have pr (x) : ph x = r ⟨x.val,reg x⟩ := rfl
  refine ⟨y,(eq _ _ k₂).symm ▸ ⟨ph,red,fun x z hx => ?_⟩,?_⟩
  · rw [← map_pow,← sub_eq_zero,← map_sub,pr,zero]
    have := pow _ (reg x)
    rw [hx] at this
    exact this
  rintro _ ⟨m,c,hi,hsp,M,hM,rfl⟩
  refine PushforwardTraceFormula.trace h pts_holds tm_holds₅ T r
    (ε.surjective.comp IsLocalRing.residue_surjective) zero u ph reg pr red n hn y k₁ (fun z hz => ?_)
    c hi hsp M hM
  rw [k₂,← map_pow,← map_sub]
  exact (SpecializationValuationComparison.lt_of P.e (wO T.gs) _).mpr (pow z hz)

omit [IsScalarTower k A B] in
theorem GoodFiber.unramified {a : A} (G : GoodFiber k P b R a)
    (hb : Base k (AlgebraicClosure k) ℓ) (Y : LadicGaloisSystem ℓ A)
    (h : ∀ y : Γ, R.ρ y = 1 → (∀ r ∈ ContinuousRowCocycles R (ImageFixingElements P.e) J₀,
      cj R y r = r) → Y.ρ (P.q y) = 1) :
    ∃ d, a ∣ d ∧ Nice k A d ∧ Y.Unr (AlgebraicClosure k) k d := by
  apply branchLocusPurity_of_smooth_factoriality smooth_factoriality_holds k k₀ ℓ A a Y hb G.nice
  intro O g rank m z i
  obtain ⟨y,rfl,e,u⟩ := G.inertia O g rank ⟨m,z⟩ i
  exact h y e u

end Projection
end Relative
end CatLib.Frobenius.Gln
