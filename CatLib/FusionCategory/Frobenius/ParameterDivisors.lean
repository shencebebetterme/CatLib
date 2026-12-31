/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 13:58:50 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SectorOrders
public import CatLib.FusionCategory.Frobenius.AxisPoles
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-! # Valuations over irreducible divisors of a parameter field -/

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
variable {q : MvPolynomial J k} {G : Type} [Group G] {ρ : G →* RingAut N}

structure Divisor (z : J → N) (q : MvPolynomial J k) (W : ValuationSubring N) : Prop where
  prime : Prime q
  mem : ∀ f : MvPolynomial J k, aeval z f ∈ W
  small : ∀ f : MvPolynomial J k, W.valuation (aeval z f) < 1 ↔ q ∣ f

theorem divisor_exists (ind : AlgebraicIndependent k z) (p : Prime q) :
    ∃ W : ValuationSubring N, Divisor z q W := by
  let I := Ideal.span {q}
  have : I.IsPrime := (Ideal.span_singleton_prime p.ne_zero).mpr p
  let f := (algebraMap (MvPolynomial J k ⧸ I) (FractionRing (MvPolynomial J k ⧸ I))).comp
    (Ideal.Quotient.mk I)
  obtain ⟨W,m,t⟩ := center (e := (aeval z : MvPolynomial J k →ₐ[k] N).toRingHom) ind f
  refine ⟨W,p,m,fun a => (t a).trans ?_⟩
  unfold f
  rw [RingHom.comp_apply,map_eq_zero_iff _ (IsFractionRing.injective _ _),
    Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton

namespace Divisor

variable (d : Divisor z q W)
include d

theorem unit {f} (h : ¬ q ∣ f) : W.valuation (aeval z f) = 1 :=
  ((W.valuation_le_one_iff _).mpr (d.mem f)).eq_of_not_lt fun e => h ((d.small _).mp e)

theorem at_const (a : k) (ne : a ≠ 0) : W.valuation (algebraMap k N a) = 1 := by
  rw [← aeval_C z a]
  exact d.unit fun m => d.prime.not_isUnit (isUnit_of_dvd_unit m (ne.isUnit.map C))

theorem many [Infinite k] (fixed : ∀ a : k, algebraMap k N a ∈ invariants ρ) :
    ManyUnits ρ W := by
  have e : (({0} : Set k)ᶜ).Infinite := (finite_singleton _).infinite_compl
  refine ⟨_,e.image (algebraMap k N).injective.injOn,
    image_subset_iff.mpr (fun a _ => fixed a),forall_mem_image.mpr (fun a h => d.at_const a h),?_⟩
  rintro _ ⟨a,_,rfl⟩ _ ⟨b,_,rfl⟩ ne
  rw [← map_sub]
  exact d.at_const _ (sub_ne_zero.mpr (fun e => ne (congrArg _ e)))

theorem size {f : MvPolynomial J k} (ne : f ≠ 0) :
    ∃ a : ℕ, W.valuation (aeval z f) = W.valuation (aeval z q) ^ a := by
  obtain ⟨c,e,r⟩ := (d.prime.finiteMultiplicity_iff_ne_zero.mpr ne).exists_eq_pow_mul_and_not_dvd
  rw [e,map_mul,map_pow,map_mul,map_pow,d.unit r,mul_one]
  exact ⟨_,rfl⟩

theorem cyclic (gal : Over ρ (IntermediateField.adjoin k (range z))) :
    Loops.Cyclic ρ W (aeval z q) := by
  intro x m n
  obtain ⟨a,b,u⟩ := (IntermediateField.mem_adjoin_range_iff _ z x).mp ((gal.fixed _).mp m)
  have nb : aeval z b ≠ 0 := fun h => n (by rw [u,h,div_zero])
  have h : b ≠ 0 := fun z => nb (by rw [z,map_zero])
  have e : aeval z b * x = aeval z a := (mul_comm _ _).trans ((eq_div_iff nb).mp u)
  have na : a ≠ 0 := fun z => mul_ne_zero nb n (e.trans (z ▸ map_zero _))
  obtain ⟨i,t⟩ := d.size h
  obtain ⟨j,w⟩ := d.size na
  exact ⟨i,j,by rw [← w,← t,← map_mul,mul_comm,e]⟩

theorem fraction {x : N} (hx : x ∈ IntermediateField.adjoin k (range z)) (m : x ∈ W) :
    ∃ a b : MvPolynomial J k, (¬ q ∣ b) ∧ x * aeval z b = aeval z a := by
  obtain ⟨a,b,_,rel,e⟩ := Axis.rational_fraction hx
  refine ⟨a,b,fun h => ?_,(mul_comm _ _).trans e⟩
  have r : W.valuation (aeval z a) < 1 := by
    rw [← e,map_mul]
    exact (mul_le_of_le_one_right zero_le ((W.valuation_le_one_iff _).mpr m)).trans_lt
      ((d.small b).mpr h)
  exact d.prime.not_isUnit (rel ((d.small _).mp r) h)

end Divisor

end Mixed

end CatLib.Frobenius.External.Companion.Specialization
