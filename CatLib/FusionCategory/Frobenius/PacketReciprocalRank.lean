/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:08:26 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketTailWeights
public import CatLib.FusionCategory.Frobenius.PacketExchangeExcess

/-! # Combining three rank obstructions over reciprocal weights -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {n r : ℕ} {S : Finset ℕ}
    {l p q c : S} (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "D" => packetStep (S := S) n r p q
local notation "N" => packet (n := n) r p q
local notation "T" => bothEnds (S := S) n r
open Defect



/-- Upper bound for the number of independent projected classes in a
single tail eigenspace. All ingredients are dimensions of matrix spaces. -/
def sectorLimit (l p q c : S) (a : ℂ) : ℕ :=
  min (excessDimension B l p q c a) (min
    ((finrank ℂ (exchangeSector B l p q c a) - sectorBase B l p q c a) / (S.card - 4))
    ((finrank ℂ (jointSector B l p q c a) - freeRows B l p q c a) / (S.card - 5)))

def totalLimit (l p q c : S) : ℕ :=
  ∑ a ∈ Polynomial.nthRootsFinset r (1 : ℂ),
    min (sectorLimit B l p q c a) (sectorLimit B l p q c a⁻¹)

def ReciprocalTests (l p q c : S) : Prop :=
  (∀ a : ℂ, finrank ℂ (sectorMaps B l p q c a) =
    finrank ℂ (sectorMaps B l p q c a⁻¹)) ∧
  (∀ a : ℂ, finrank ℂ (jointSector B l p q c a) + finrank ℂ (fullRows B l p q c a) +
    finrank ℂ (sectorMaps B l p q c a) ≤ finrank ℂ (exchangeSector B l p q c a)) ∧
  finrank ℂ (commutant B p q) ≤ totalLimit B l p q c

variable {B} [FiniteDimensional ℂ B] {b : cocycles₁ B} {x : S → B}
    (w : WindowWitness B b x) (six : 6 ≤ S.card) (pq : Gap p q) (qc : Gap q c)
    (first : ∀ i : S, p ≤ i) (last : ∀ i : S, i ≤ l)

private theorem limit_div {base m k bound : ℕ} (pos : 0 < m) (h : base + m*k ≤ bound) :
    k ≤ (bound - base) / m := by
  rw [Nat.le_div_iff_mul_le pos,mul_comm]
  omega

include six pq qc first last
include w in
theorem sector_limit (a : ℂ) :
    finrank ℂ (invisible B) * finrank ℂ (sectorMaps B l p q c a) ≤ sectorLimit B l p q c a := by
  refine le_min ?_ (le_min (limit_div (by omega) (exchange_sector_rank w six pq qc first last a))
    (limit_div (by omega) (joint_sector_rank w six pq qc first last a)))
  have h := exchange_excess w six pq qc first last a
  unfold excessDimension
  omega

include w in
theorem total_limit :
    finrank ℂ (invisible B) * finrank ℂ (commutant B p q) ≤ totalLimit B l p q c := by
  unfold totalLimit
  rw [← sector_total w pq qc first last,Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => le_min (sector_limit w six pq qc first last a) ?_
  rw [sector_reciprocal w pq qc first last a]
  exact sector_limit w six pq qc first last a⁻¹

include w in
theorem reciprocal_tests : ReciprocalTests B l p q c := by
  let := Defect.finite B w.ok w.size w.level w.irr
  have pos : 0 < finrank ℂ (invisible B) := Submodule.one_le_finrank_iff.mpr (missed w)
  refine ⟨sector_reciprocal w pq qc first last,fun a => ?_,
    (Nat.le_mul_of_pos_left _ pos).trans (total_limit w six pq qc first last)⟩
  exact (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ pos) _).trans
    (exchange_excess w six pq qc first last a)

theorem detect_reciprocal (ok : S ⊆ Finset.Icc 1 n) (hr : 0 < r) (irr : B.ρ.IsIrreducible)
    (small : totalLimit B l p q c < finrank ℂ (commutant B p q)) :
    JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B := by
  intro β loc
  by_contra fail
  choose y hy using omitted B β ok (by omega) loc
  have u : WindowWitness B β y := ⟨hr,ok,by omega,irr,loc,fail,hy⟩
  exact small.not_ge (reciprocal_tests u six pq qc first last).2.2

end CatLib.Frobenius.External.Chord.PacketTest
