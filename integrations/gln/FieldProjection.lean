/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 07:03:30 +08:00
-/
import integrations.gln.RationalValuation
import integrations.gln.GenericBounds
import AnabelianGeometry.Foundations.EtaleCohomology.Pushforward.RelativeCurve
import AnabelianGeometry.Foundations.EtaleCohomology.Pushforward.GaloisSurjectivity
import CatLib.FusionCategory.Frobenius.RelativeSection

/-! # Restriction to the horizontal field

For a polynomial projection, the Galois group of the total field
maps onto that of the base, preserving the action on constants.
Only inertia in the open part of the generic fiber is killed.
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
open SpecializationCocycleGluing PushforwardTraceFormula

structure Projection (A B : Type) [CommRing A] [IsDomain A]
    [CommRing B] [IsDomain B] [Algebra A B] where
  e : FractionFieldClosure A →+* FractionFieldClosure B
  base : ∀ x : A, e (algebraMap A _ x) = algebraMap B _ (algebraMap A B x)
  q : FractionFieldGaloisGroup B →* FractionFieldGaloisGroup A
  cont : Continuous q
  onto : Function.Surjective q
  act : ∀ g x, e (q g x) = g (e x)

variable {A B : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B]
local notation "L₀" => FractionFieldClosure A
local notation "Ω" => FractionFieldClosure B
local notation "Γ₀" => FractionFieldGaloisGroup A
local notation "Γ" => FractionFieldGaloisGroup B

theorem exists_projection {x : B} (h : Algebra.adjoin A {x} = ⊤)
    (t : Transcendental A x) (inj : Function.Injective (algebraMap A B)) :
    Nonempty (Projection A B) := by
  have i : Function.Injective (algebraMap B Ω) := by
    rw [IsScalarTower.algebraMap_eq B (FractionRing B) Ω]
    exact (algebraMap (FractionRing B) Ω).injective.comp (IsFractionRing.injective B _)
  let r := (algebraMap B Ω).comp (algebraMap A B)
  have j : Function.Injective r := i.comp inj
  let v : FractionRing A →+* Ω := IsFractionRing.lift j
  let := v.toAlgebra
  let e := (IsAlgClosed.lift (R := FractionRing A) (S := L₀) (M := Ω)).toRingHom
  have he (a : A) : e (algebraMap A _ a) = algebraMap B _ (algebraMap A B a) := by
    rw [IsScalarTower.algebraMap_apply A (FractionRing A)]
    exact ((IsAlgClosed.lift (R := FractionRing A) (S := L₀) (M := Ω)).commutes _).trans
      (IsFractionRing.lift_algebraMap j a)
  obtain ⟨q,c,eq⟩ := PushforwardCocycleRestriction.res e
    (fun g y => by rw [he,galois_apply_algebraMap])
  refine ⟨e,he,q,c,?_,eq⟩
  intro g
  obtain ⟨a,u⟩ := RealPushforwardTranscendenceDegree.onto h t e he g
  exact ⟨a,AlgEquiv.ext fun y => e.injective ((eq _ _).trans (u y))⟩

namespace Projection
variable (P : Projection A B) (b : B)

theorem fixes (g : Γ) (x : A) : g (P.e (algebraMap A _ x)) = P.e (algebraMap A _ x) := by
  rw [P.base,galois_apply_algebraMap]

theorem degree (k : Type) [Field k] (g : Γ) (n : ℕ) : Deg k (P.q g) n ↔ Deg k g n := by
  constructor
  · intro h x hx
    let := P.e.toAlgebra
    obtain ⟨m,hm,w⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
    have int : IsIntegral L₀ x := IsIntegral.of_pow hm (w ▸ isIntegral_one)
    obtain ⟨z,rfl⟩ := int.mem_range_algebraMap_of_minpoly_splits (K := L₀) (IsAlgClosed.splits _)
    have hz : IsOfFinOrder z := isOfFinOrder_iff_pow_eq_one.mpr
      ⟨m,hm,P.e.injective (by rw [map_pow,map_one]; exact w)⟩
    change g (P.e z) = P.e z ^ _
    rw [← P.act,h z hz,map_pow]
  intro h x hx
  apply P.e.injective
  rw [P.act,map_pow]
  exact h _ (P.e.toMonoidHom.isOfFinOrder hx)

theorem geometric (g : Γ) : P.q g ∈ G0 A ↔ g ∈ G0 B := by
  have e := P.degree ℚ g 0
  rw [deg_zero,deg_zero] at e
  exact e

theorem kernel (g : Γ) : P.q g = 1 ↔ g ∈ ImageFixingElements P.e := by
  constructor
  · intro h x
    rw [← P.act,h]
    rfl
  intro h
  exact AlgEquiv.ext fun x => P.e.injective ((P.act _ _).trans (h x))

theorem vertical (g : Γ) (h : g ∈ ChartInertia b P.e ⊤ ⊤) : P.q g = 1 := by
  obtain ⟨W,_,_,m,k⟩ := h
  have mem (x : L₀) : P.e x ∈ W := show x ∈ W.comap P.e by rw [m]; trivial
  apply AlgEquiv.ext
  intro x
  apply (specialize P.e W m).injective
  change residue W ⟨_,mem (P.q g x)⟩ = residue W ⟨_,mem x⟩
  rw [← sub_eq_zero,← map_sub,residue_eq_zero_iff,ValuationSubring.valuation_lt_one_iff]
  change W.valuation (P.e (P.q g x) - P.e x) < 1
  rw [P.act]
  exact k.2 _ (mem x)

def group : RelativeGroup Γ Γ₀ where
  p := P.q
  cont := P.cont
  onto := P.onto
  J := ChartInertia b P.e ⊤ ⊤
  vertical := P.vertical b
  stable x h g := by simpa only [inv_inv] using conj_mem_Jn P.fixes g⁻¹ x h

theorem inertia (k : Type) [Field k] [Algebra k B] [Algebra.FiniteType k B]
    (g : Γ) (h : g ∈ (P.group b).J) : At k b 0 g := by
  obtain ⟨W,_,m,_,l⟩ := h
  refine at_point W m (fun x hx => ?_)
  rw [pow_zero,pow_one]
  exact l.2 x hx

end Projection

end Relative
end CatLib.Frobenius.Gln
