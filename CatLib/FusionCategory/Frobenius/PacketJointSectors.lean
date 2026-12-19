/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:58:45 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketSliceIntersection

/-! # Simultaneous fixed vectors forced in every tail sector -/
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

def jointSector (l p q c : S) (a : ℂ) :=
  tailSector B l c a ⊓ LinearMap.ker (changeMap B p c) ⊓ LinearMap.ker (changeMap B q l)

def freeRows (l p q c : S) (a : ℂ) :=
  ∑ j ∈ interiorRows l p q c, finrank ℂ (stationary
    (fun i => B.ρ (packetStep n r p q i)) (tailSector B l c a) c p q {j})

def JointSectors (l p q c : S) : Prop :=
  ∀ a : ℂ, freeRows B l p q c a +
    (S.card - 5) * finrank ℂ (sectorMaps B l p q c a) ≤ finrank ℂ (jointSector B l p q c a)

variable {B} [FiniteDimensional ℂ B] {b : cocycles₁ B} {x : S → B}
    (w : WindowWitness B b x) (six : 6 ≤ S.card) (pq : Gap p q) (qc : Gap q c)
    (first : ∀ i : S, p ≤ i) (last : ∀ i : S, i ≤ l)

include w six pq qc first last

theorem stationary_endpoints (a : ℂ) :
    stationary Dρ (tailSector B l c a) c p q (interiorRows l p q c) = jointSector B l p q c a := by
  have left : B.ρ (D c) = P := by
    have eq := map_mul B.ρ (T q c) (T q c)⁻¹
    rw [mul_inv_cancel,map_one,side_linear w six (.inl qc),one_mul] at eq
    rw [packetStep,both_swap n r c p,both_swap n r c q,map_mul,← eq,mul_one]
  unfold stationary
  rw [sector_endpoints w six pq qc first last]
  ext v
  simp only [jointSector,changeMap,Submodule.mem_inf,LinearMap.mem_ker,LinearMap.sub_apply,
    End.one_apply,sub_eq_zero,left,map_mul,End.mul_apply]
  exact ⟨fun ⟨⟨h,t⟩,g⟩ => ⟨⟨h,g⟩,by rwa [g] at t⟩,
    fun ⟨⟨h,g⟩,t⟩ => ⟨⟨h,by rwa [g]⟩,g⟩⟩

theorem joint_sector_rank (a : ℂ) :
    freeRows B l p q c a + (S.card - 5) *
      (finrank ℂ (invisible B) * finrank ℂ (sectorMaps B l p q c a)) ≤
      finrank ℂ (jointSector B l p q c a) := by
  have lp : CyclicGap l p := .inr ⟨(pq.lt.trans qc.lt).trans_le (last c),fun i => ⟨first i,last i⟩⟩
  have cl : c < l := lt_of_le_of_ne (last c)
    (CyclicGap.three w.size lp (.inl pq) (.inl qc)).symm
  have count := stationary_count (p := p) (q := q) Dρ (tailSector B l c a) c
    (interiorRows l p q c) (finrank ℂ (invisible B) * finrank ℂ (sectorMaps B l p q c a))
    (fun _ hi _ hj _ => slice_intersection w pq qc first last a cl hi hj)
  rw [stationary_endpoints w six pq qc first last,interior_card pq qc cl, Nat.sub_sub] at count
  exact count

theorem joint_sectors : JointSectors B l p q c := by
  let := Defect.finite B w.ok w.size w.level w.irr
  have pos : 0 < finrank ℂ (invisible B) := Submodule.one_le_finrank_iff.mpr (missed w)
  intro a
  exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ pos)) _)
    (joint_sector_rank w six pq qc first last a)

end CatLib.Frobenius.External.Chord.PacketTest
