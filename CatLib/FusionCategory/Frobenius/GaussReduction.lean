/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 13:41:12 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.VerticalSeparation
public import CatLib.FusionCategory.Frobenius.ValuationSeparation
public import CatLib.FusionCategory.Frobenius.PolynomialCharts
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! # Gauss points over the generic point of the residue chart -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Mixed

open IsLocalRing MvPolynomial
variable {J k N : Type} [Field k] [Field N] [Algebra k N]
    {V : ValuationSubring k} {W : ValuationSubring N} {z : J → N}

theorem center {R K : Type} [CommRing R] [Field K] {e : R →+* N}
    (inj : Injective e) (f : R →+* K) :
    ∃ W : ValuationSubring N, (∀ x, e x ∈ W) ∧ ∀ x, W.valuation (e x) < 1 ↔ f x = 0 := by
  let I := RingHom.ker f
  have : I.IsPrime := RingHom.ker_isPrime f
  let A := Localization.AtPrime I
  have unit (x : I.primeCompl) : IsUnit (e x) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff e inj).mpr
      (fun h => x.2 (h.symm ▸ Ideal.zero_mem _)))
  let u : A →+* N := IsLocalization.lift unit
  obtain ⟨W,h,l⟩ := exists_factor_valuationRing u
  have eq (x) : u (algebraMap R A x) = e x := IsLocalization.lift_eq unit x
  refine ⟨W,fun x => eq x ▸ h (algebraMap R A x),fun x => ?_⟩
  rw [← eq,← show (u.codRestrict W.toSubring h (algebraMap R A x)) ∈ maximalIdeal W ↔
    W.valuation (u (algebraMap R A x)) < 1 from W.valuation_lt_one_iff _]
  change ¬ IsUnit (u.codRestrict W.toSubring h (algebraMap R A x)) ↔ _
  rw [isUnit_map_iff]
  exact IsLocalization.AtPrime.to_map_mem_maximal_iff A I x

def scalar (V : ValuationSubring k) (N : Type) [Field N] [Algebra k N] : V →+* N :=
  (algebraMap k N).comp V.subtype

def atVars (V : ValuationSubring k) (z : J → N) := eval₂Hom (scalar V N) z

theorem evaluate_map (V : ValuationSubring k) (z : J → N) (f : MvPolynomial J V) :
    aeval z (MvPolynomial.map V.subtype f) = atVars V z f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [atVars,scalar]
  | add f g a b => rw [map_add,map_add,map_add,a,b]
  | mul_X f i a => rw [map_mul,map_mul,map_mul,a]; simp [atVars]

theorem atVars_inj (V : ValuationSubring k) (ind : AlgebraicIndependent k z) :
    Injective (atVars V z) := by
  intro x y h
  rw [← evaluate_map,← evaluate_map] at h
  exact MvPolynomial.map_injective V.subtype Subtype.val_injective (ind h)

/-- At the generic residue point, a polynomial in the parameters is
small exactly when all its coefficients reduce to zero. -/
structure Gauss (V : ValuationSubring k) (W : ValuationSubring N) (z : J → N) : Prop where
  integral : ∀ f, atVars V z f ∈ W
  small : ∀ f, W.valuation (atVars V z f) < 1 ↔ MvPolynomial.map (residue V) f = 0

theorem gauss_exists (V : ValuationSubring k) (ind : AlgebraicIndependent k z) :
    ∃ W : ValuationSubring N, Gauss V W z := by
  let h := (algebraMap (MvPolynomial J (ResidueField V)) (FractionRing (MvPolynomial J (ResidueField V)))).comp
    (MvPolynomial.map (residue V))
  obtain ⟨W,u,t⟩ := center (atVars_inj V ind) h
  exact ⟨W,u,fun f => (t f).trans (map_eq_zero_iff _
    (IsFractionRing.injective (MvPolynomial J (ResidueField V)) (FractionRing (MvPolynomial J (ResidueField V)))))⟩

namespace Gauss
variable (h : Gauss V W z)

include h

theorem spec (c : V) : scalar V N c ∈ W := by simpa [atVars] using h.integral (C c)

theorem vars (i : J) : z i ∈ W := by simpa [atVars] using h.integral (X i)

theorem on_coeff (c : V) :
    W.valuation (scalar V N c) < 1 ↔ c ∈ maximalIdeal V := by
  simpa [atVars,residue_eq_zero_iff] using h.small (C c)

theorem regular (c : k) : algebraMap k N c ∈ W ↔ c ∈ V := by
  refine ⟨fun m => ?_,fun a => h.spec ⟨c,a⟩⟩
  by_contra e
  have ne : c ≠ 0 := fun t => e (t ▸ V.zero_mem)
  let d : V := ⟨c⁻¹,(V.mem_or_inv_mem c).resolve_left e⟩
  have b : W.valuation (scalar V N d) < 1 :=
    (h.on_coeff d).mpr ((V.valuation_lt_one_iff _).mpr
      (V.mem_nonunits_iff.mp (V.inv_mem_nonunits_iff.mpr (Or.inr e))))
  have v := mul_lt_of_lt_one_left (W.valuation.pos_iff.mpr
    ((map_ne_zero_iff _ (algebraMap k N).injective).mpr ne)) b
  have eq : scalar V N d * algebraMap k N c = 1 := by
    change algebraMap k N c⁻¹ * _ = _
    rw [← map_mul,inv_mul_cancel₀ ne,map_one]
  rw [← map_mul,eq,map_one] at v
  exact v.not_ge ((W.valuation_le_one_iff _).mpr m)

end Gauss

end Mixed

end CatLib.Frobenius.External.Companion.Specialization
