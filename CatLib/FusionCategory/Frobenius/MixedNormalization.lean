/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 15:03:02 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DivisorIntersection

/-! # The integral closure as an intersection of bounded rings -/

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

def integralRing (D : Subring N) : Subring N := (integralClosure D N).toSubring

theorem base_int : D ≤ integralRing D :=
  fun x h => isIntegral_algebraMap (x := (⟨x,h⟩ : D))

theorem int_stable (e : D ≤ invariants ρ) : Stable ρ (integralRing D) := by
  intro g x m
  let f : N →ₐ[D] N := { (ρ g).toRingHom with commutes' := fun x => e x.2 g }
  exact (show IsIntegral D x from m).map f

theorem int_le {U : ValuationSubring N} (a : D ≤ U.toSubring) :
    integralRing D ≤ U.toSubring := by
  intro x m
  have h : IsIntegral U x := RingHom.IsIntegralElem.of_comp (f := Subring.inclusion a)
    (g := U.subtype) (show D.subtype.IsIntegralElem x from m)
  obtain ⟨u,e⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral h
  exact e ▸ u.2

def locus (k : Type) [Field k] [Algebra k N] (z : J → N)
    (ρ : G →* RingAut N) (D : Subring N) (U : ValuationSubring N) : Prop :=
  D ≤ U.toSubring ∧ Distinct ρ U ∧ ∃ p : MvPolynomial J k, Divisor z p U

def hull (k : Type) [Field k] [Algebra k N] (z : J → N) (ρ : G →* RingAut N)
    (D : Subring N) (W : ValuationSubring N) : Subring N :=
  bounded ρ W ⊓ ⨅ U, ⨅ (_ : locus k z ρ D U), bounded ρ U

theorem hull_iff :
    x ∈ hull k z ρ D W ↔ x ∈ bounded ρ W ∧ ∀ U, locus k z ρ D U → x ∈ bounded ρ U := by
  simp [hull,Subring.mem_iInf]

theorem hull_stable : Stable ρ (hull k z ρ D W) := by
  intro g x m
  obtain ⟨a,b⟩ := hull_iff.mp m
  exact hull_iff.mpr ⟨bounded_stable g _ a,fun U v => bounded_stable g _ (b U v)⟩

namespace Tests
variable (t : Tests V z ρ D b W)
include t

theorem int_le_bounded : integralRing D ≤ bounded ρ W :=
  fun _ h => bounded_iff.mpr fun g => int_le t.below (int_stable t.fixed g _ h)

theorem int_le_hull : integralRing D ≤ hull k z ρ D W :=
  fun _ h => hull_iff.mpr ⟨t.int_le_bounded h,fun _ v => bounded_iff.mpr fun g =>
    int_le v.1 (int_stable t.fixed g _ h)⟩

theorem intersection : hull k z ρ D W ⊓ invariants ρ = D := by
  apply le_antisymm
  · intro a m
    obtain ⟨w,u⟩ := hull_iff.mp m.1
    exact t.test_fixed m.2 (bounded_le w) fun U l d p v => bounded_le (u U ⟨l,d,p,v⟩)
  exact le_inf (base_int.trans t.int_le_hull) t.fixed

theorem invariants_eq : integralRing D ⊓ invariants ρ = D :=
  le_antisymm ((inf_le_inf t.int_le_hull (le_refl _)).trans t.intersection.le)
    (le_inf base_int t.fixed)

variable [Finite G]

theorem normalize : integralRing D = hull k z ρ D W := by
  let a := hull_stable (ρ := ρ) (D := D) (W := W) (k := k) (z := z)
  have : Finite a.action.range := Finite.of_surjective _ a.action.rangeRestrict_surjective
  exact le_antisymm t.int_le_hull fun _ m =>
    a.integral (base_int.trans t.int_le_hull) t.intersection m

open Infinitesimal Affine.Jets
variable [Infinite k] [Infinite (IsLocalRing.ResidueField V)]
    {q : ℕ} {c : J → V} {h : 0 < q} {τ : N →+* Truncated N q}

theorem regular (a : Taylor z (fun i => (c i).val) h τ) :
    ∀ x ∈ integralRing D, τ x ∈ jets q (integralRing D) := by
  rw [t.normalize]
  intro x m
  obtain ⟨P,e⟩ := Infinitesimal.onto _ (τ x)
  rw [← e,cut_mem]
  obtain ⟨w,u⟩ := hull_iff.mp m
  intro i hi
  apply hull_iff.mpr
  constructor
  · have r := Taylor.vertical t.over t.vertical t.gauss a x w
    rw [← e] at r
    exact cut_mem.mp r i hi
  intro U v
  obtain ⟨p,o⟩ := v.2.2
  have r := a.horizontal t.over v.2.1 o x (u U v)
  rw [← e] at r
  exact cut_mem.mp r i hi

end Tests

end Mixed

end CatLib.Frobenius.External.Companion.Specialization
