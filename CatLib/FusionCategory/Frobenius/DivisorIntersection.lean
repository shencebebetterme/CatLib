/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 15:02:18 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RegularTaylor

/-! # Determining the mixed characteristic chart by valuations -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Mixed

open Arrangement MvPolynomial
variable {J k N G : Type} [Field k] [Field N] [Algebra k N] [Group G]
    {V : ValuationSubring k} {W : ValuationSubring N} {z : J → N} {ρ : G →* RingAut N}
variable {b : MvPolynomial J V} {D : Subring N} {x : N}

theorem divides_power {R : Type} [CommMonoidWithZero R] [UniqueFactorizationMonoid R]
    {a d : R} (n : a ≠ 0) (t : ∀ p, Prime p → p ∣ a → p ∣ d) :
    ∃ m : ℕ, a ∣ d ^ m := by
  induction a using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (n rfl).elim
  | h₂ x h => exact ⟨0,h.dvd⟩
  | h₃ a p nz pr ih =>
    obtain ⟨m,v⟩ := ih nz (fun q h l => t q h (dvd_mul_of_dvd_right l _))
    exact ⟨m+1,by rw [pow_succ']; exact mul_dvd_mul (t p pr (dvd_mul_right _ _)) v⟩

abbrev fixedField (k : Type) [Field k] [Algebra k N] (z : J → N) :=
  IntermediateField.adjoin k (range z)

theorem fixed_atVars (gal : Over ρ (fixedField k z)) (a : MvPolynomial J V) :
    atVars V z a ∈ invariants ρ := by
  rw [← evaluate_map]
  exact (gal.fixed _).mpr (Infinitesimal.poly_mem _ _ _)

theorem bounded_fixed {W : ValuationSubring N} (fix : x ∈ invariants ρ) :
    x ∈ bounded ρ W ↔ x ∈ W :=
  ⟨fun h => bounded_le h,fun m => bounded_iff.mpr fun g => by rw [fix g]; exact m⟩

theorem parameters_fixed (gal : Over ρ (fixedField k z))
    (params : Parameters (scalar V N) z D b) : D ≤ invariants ρ := by
  obtain ⟨u,_,p⟩ := params.unit
  have le : poly (scalar V N) z ≤ invariants ρ := by
    rintro _ ⟨a,rfl⟩
    exact fixed_atVars gal a
  exact p.contains le (inv_unit _ (le p.mem))

theorem parameters_mem (params : Parameters (scalar V N) z D b)
    (mem : ∀ a, atVars V z a ∈ W) (v : W.valuation (atVars V z b) = 1) : D ≤ W.toSubring := by
  obtain ⟨u,e,p⟩ := params.unit
  apply p.contains
  · rintro _ ⟨a,rfl⟩; exact mem a
  change _ ∈ W
  rw [← W.valuation_le_one_iff,Units.val_inv_eq_inv_val,map_inv₀,e]
  change (W.valuation (atVars V z b))⁻¹ ≤ 1
  rw [v,inv_one]

/-- Tests above the residue generic point and all horizontal prime divisors
that meet the given principal open. -/
structure Tests (V : ValuationSubring k) (z : J → N) (ρ : G →* RingAut N)
    (D : Subring N) (b : MvPolynomial J V) (W : ValuationSubring N) : Prop where
  over : Over ρ (fixedField k z)
  ind : AlgebraicIndependent k z
  chart : Parameters (scalar V N) z D b
  gauss : Gauss V W z
  unit : W.valuation (atVars V z b) = 1
  vertical : Distinct ρ W
  horizontal : ∀ p : MvPolynomial J k, Prime p → ¬ p ∣ MvPolynomial.map V.subtype b →
    ∃ U, Divisor z p U ∧ Distinct ρ U

namespace Tests
variable (t : Tests V z ρ D b W)
include t

theorem fixed : D ≤ invariants ρ := parameters_fixed t.over t.chart

theorem below : D ≤ W.toSubring := parameters_mem t.chart t.gauss.integral t.unit

theorem inside : D ≤ bounded ρ W :=
  fun _ m => (bounded_fixed (t.fixed m)).mpr (t.below m)

theorem local_below {U : ValuationSubring N} {p} (u : Divisor z p U)
    (n : ¬p ∣ MvPolynomial.map V.subtype b) : D ≤ U.toSubring :=
  parameters_mem t.chart (fun a => by rw [← evaluate_map]; exact u.mem _)
    (by rw [← evaluate_map]; exact u.unit n)

theorem test_fixed (m : x ∈ invariants ρ) (a : x ∈ W)
    (v : ∀ U : ValuationSubring N, D ≤ U.toSubring → Distinct ρ U →
      ∀ p : MvPolynomial J k, Divisor z p U → x ∈ U) : x ∈ D := by
  obtain ⟨P,Q,n,rel,e⟩ := Axis.rational_fraction ((t.over.fixed _).mp m)
  have d (p) (pr : Prime p) (dv : p ∣ Q) : p ∣ MvPolynomial.map V.subtype b := by
    by_contra h
    obtain ⟨U,u,f⟩ := t.horizontal p pr h
    have z' : U.valuation (aeval z P) < 1 := by
      rw [← e,map_mul]
      exact (mul_le_of_le_one_right zero_le
        ((U.valuation_le_one_iff _).mpr (v U (t.local_below u h) f p u))).trans_lt ((u.small Q).mpr dv)
    exact pr.not_isUnit (rel ((u.small _).mp z') dv)
  obtain ⟨r,c,w⟩ := divides_power n d
  obtain ⟨u,eq,p⟩ := t.chart.unit
  have eu : u.val = aeval z (MvPolynomial.map V.subtype b) := eq.trans (evaluate_map _ _ _).symm
  have e' : u.val ^ r * x = aeval z (c * P) := by
    rw [eu,← map_pow,w,map_mul,map_mul,← e]; ring
  have reg : aeval z (c * P) ∈ W := by
    rw [← e']
    exact W.toSubring.mul_mem (W.pow_mem (t.below (p.le p.mem)) _) a
  obtain ⟨f,l⟩ := t.gauss.polynomial reg
  rw [← l,evaluate_map] at e'
  have h := D.mul_mem (D.pow_mem p.inv r) (p.le (show atVars V z f ∈ poly (scalar V N) z from ⟨_,rfl⟩))
  rwa [← e',← mul_assoc,← mul_pow,Units.inv_mul,one_pow,one_mul] at h

end Tests

end Mixed

end CatLib.Frobenius.External.Companion.Specialization
