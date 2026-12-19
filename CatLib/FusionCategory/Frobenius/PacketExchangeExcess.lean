/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:07:39 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketJointSectors

/-! # The contribution beyond simultaneous fixed vectors in each tail sector -/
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



local notation "Dρ" => (fun i => B.ρ (D i))
local notation "P" => B.ρ (T p c)
local notation "Q" => B.ρ (T q l)
local notation "R" => B.ρ (T c l)

def fullRows (l p q c : S) (a : ℂ) :=
  slice (fun i => B.ρ (packetStep n r p q i)) (tailSector B l c a) p q c ∅

def excessDimension (l p q c : S) (a : ℂ) :=
  finrank ℂ (exchangeSector B l p q c a) -
    (finrank ℂ (jointSector B l p q c a) + finrank ℂ (fullRows B l p q c a))

variable {B} [FiniteDimensional ℂ B] {b : cocycles₁ B} {x : S → B}
    (w : WindowWitness B b x) (six : 6 ≤ S.card) (pq : Gap p q) (qc : Gap q c)
    (first : ∀ i : S, p ≤ i) (last : ∀ i : S, i ≤ l)
include w six pq qc first last

theorem exchange_excess (a : ℂ) :
    finrank ℂ (jointSector B l p q c a) + finrank ℂ (fullRows B l p q c a) +
      finrank ℂ (invisible B) * finrank ℂ (sectorMaps B l p q c a) ≤
        finrank ℂ (exchangeSector B l p q c a) := by
  have lp : CyclicGap l p := .inr ⟨(pq.lt.trans qc.lt).trans_le (last c),fun i => ⟨first i,last i⟩⟩
  have cl : c < l := lt_of_le_of_ne (last c)
    (CyclicGap.three w.size lp (.inl pq) (.inl qc)).symm
  let J := interiorRows l p q c
  let H := tailSector B l c a
  let Y := slice Dρ H p q c
  let A := B.ρ (D c) - 1
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < J.card by
    unfold J; rw [interior_card pq qc cl]; omega)
  have small := slice_intersection w pq qc first last a cl hi hi
  rw [inf_idem] at small
  have inc : (Y {i}).map A ≤ (Y J).map A :=
    Submodule.map_mono (slice_mono _ _ _ (by simpa using hi))
  have count := slice_dim (Y J) A
  have fixed : Y J ⊓ LinearMap.ker A = jointSector B l p q c a :=
    stationary_endpoints w six pq qc first last a
  have total : Y J = exchangeSector B l p q c a := sector_endpoints w six pq qc first last a
  rw [fixed,add_comm,show finrank ℂ (Y J) = _ from congrArg (fun U : Submodule ℂ B => finrank ℂ U) total] at count
  rw [add_assoc,← count]
  exact Nat.add_le_add_left (small.trans (Submodule.finrank_mono inc)) _

end CatLib.Frobenius.External.Chord.PacketTest
