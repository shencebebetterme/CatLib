/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:36:15 +08:00
-/
module

public import CatLib.FusionCategory.Witt.PointedGenerators
public import CatLib.FusionCategory.Witt.Coordinates

/-! # Explicit coordinates for pointed Witt classes

The level-one lines, norm planes and the Ising square give isomorphisms
on each primary subgroup. The evaluation formulas make the coordinates
usable in either direction, including for equality tests on products.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt
open Signature.Pointed WZW.Generation
open scoped DirectSum
local notation "J" => classOf Ising.model
local notation "two" => (Subtype.mk 2 Nat.prime_two : Nat.Primes)

open Coordinates

/-- The independent order-eight and order-two generators at two. -/
def pointedTwoEquiv : ZMod 8 × ZMod 2 ≃+ pointedPrimary ℂ two :=
  pair isingSquare_order semionDifference_order
    (pointedSquare_two ▸ semionDifference_not_square) pointedPrimary_two

@[simp] theorem pointedTwoEquiv_val (a : ZMod 8) (b : ZMod 2) :
    (pointedTwoEquiv (a,b)).val = a.val • (2 • (J)) + b.val • semionDifference :=
  by unfold pointedTwoEquiv; apply pair_val

/-- At an odd prime congruent to one, use the norm plane and level-one line. -/
def pointedOneEquiv (p : Nat.Primes) (h : p.val % 4 = 1) :
    ZMod 2 × ZMod 2 ≃+ pointedPrimary ℂ p :=
  pair (primary_order p) (primeLine_order_one p h)
    (by rw [← pointedSquare_eq p (by omega)]; exact line_not_square p (primeLine_presents p))
    (pointedPrimary_one p h)

@[simp] theorem pointedOneEquiv_val (p : Nat.Primes) (h : p.val % 4 = 1) (a b : ZMod 2) :
    (pointedOneEquiv p h (a,b)).val = a.val • (primary p).val + b.val • (primeLine p).val :=
  by unfold pointedOneEquiv; apply pair_val

/-- At a prime congruent to three, the level-one line generates. -/
def pointedThreeEquiv (p : Nat.Primes) (h : p.val % 4 = 3) :
    ZMod 4 ≃+ pointedPrimary ℂ p :=
  (cycle (primeLine_order_three p h)).trans (AddEquiv.addSubgroupCongr (pointedPrimary_three p h).symm)

@[simp] theorem pointedThreeEquiv_val (p : Nat.Primes) (h : p.val % 4 = 3) (a : ZMod 4) :
    (pointedThreeEquiv p h a).val = a.val • (primeLine p).val :=
  by unfold pointedThreeEquiv; rw [AddEquiv.trans_apply,AddEquiv.addSubgroupCongr_apply,cycle_val]

/-- Adjoining the Ising class replaces its square by an order-sixteen
generator and leaves the independent involution unchanged. -/
def pointedIsingTwoEquiv :
    ZMod 16 × ZMod 2 ≃+ ↥(pointedPrimary ℂ two ⊔ isingSubgroup ℂ) :=
  pair Fermionic.ising_order semionDifference_order
    (Fermionic.isingSubgroup_eq ▸ semionDifference_not_ising) pointedPrimary_two_sup_ising

@[simp] theorem pointedIsingTwoEquiv_val (a : ZMod 16) (b : ZMod 2) :
    (pointedIsingTwoEquiv (a,b)).val = a.val • (J) + b.val • semionDifference :=
  by unfold pointedIsingTwoEquiv; apply pair_val

/-- The local coefficient groups. The `ZMod 1` coordinate is trivial. -/
abbrev PointedBlock (p : Nat.Primes) :=
  ZMod (if p.val = 2 then 8 else if p.val % 4 = 1 then 2 else 4) ×
    ZMod (if p.val % 4 = 3 then 1 else 2)

def pointedBlockEquiv (p : Nat.Primes) : PointedBlock p ≃+ pointedPrimary ℂ p := by
  by_cases h : p.val = 2
  · have e : p = two := Subtype.ext h
    subst p
    exact pointedTwoEquiv
  by_cases a : p.val % 4 = 1
  · have t : p.val % 4 ≠ 3 := by omega
    refine (AddEquiv.prodCongr (ZMod.ringEquivCongr ?_).toAddEquiv
      (ZMod.ringEquivCongr ?_).toAddEquiv).trans (pointedOneEquiv p a)
    · simp [h,a]
    · simp [t]
  have b : p.val % 4 = 3 := by
    have := p.property.eq_two_or_odd.resolve_left h
    omega
  refine (AddEquiv.prodCongr (ZMod.ringEquivCongr ?_).toAddEquiv
    (ZMod.ringEquivCongr ?_).toAddEquiv).trans
    ((AddEquiv.prodUnique (N := ZMod 1)).trans (pointedThreeEquiv p b))
  · simp [h,a]
  · simp [b]

/-- Complete coordinates on the pointed subgroup over the complex numbers. -/
def pointedCoordinates : (⨁ p, PointedBlock p) ≃+ pointedSubgroup ℂ :=
  (DFinsupp.mapRange.addEquiv pointedBlockEquiv).trans (pointedDecomposition ℂ)

@[simp] theorem pointedCoordinates_of (p : Nat.Primes) (a : PointedBlock p) :
    (pointedCoordinates (DirectSum.of PointedBlock p a)).val = (pointedBlockEquiv p a).val := by
  have e : DFinsupp.mapRange.addEquiv pointedBlockEquiv (DirectSum.of PointedBlock p a) =
      DirectSum.of _ p (pointedBlockEquiv p a) := by
    exact DirectSum.map_of (fun i => (pointedBlockEquiv i).toAddMonoidHom) p a
  rw [pointedCoordinates,AddEquiv.trans_apply,e,pointedDecomposition_of]

end CatLib.Witt
