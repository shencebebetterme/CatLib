/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:55:04 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketTailSlices

/-! # A lower bound in each joint eigenspace of the exchange and tail twists -/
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

def sectorBase (l p q c : S) (a : ℂ) :=
  finrank ℂ (slice (fun i => B.ρ (packetStep n r p q i)) (tailSector B l c a) p q c ∅) +
    ∑ j ∈ interiorRows l p q c,
      sliceLoss (fun i => B.ρ (packetStep n r p q i)) (tailSector B l c a) p q c j

def exchangeSector (l p q c : S) (a : ℂ) :=
  tailSector B l c a ⊓ LinearMap.ker (B.ρ (T q l * T p c) - 1)

def SectorBounds (l p q c : S) : Prop :=
  ∀ a : ℂ, sectorBase B l p q c a +
    (S.card - 4) * finrank ℂ (sectorMaps B l p q c a) ≤ finrank ℂ (exchangeSector B l p q c a)

theorem exchangeSector_eq {a : ℂ} (ne : a ≠ 0) :
    exchangeSector B l p q c a =
      tailSector B l c a ⊓ End.eigenspace (B.ρ (reverseWord n r l p q c)) a⁻¹ := by
  ext v
  rw [exchangeSector,Submodule.mem_inf,Submodule.mem_inf,LinearMap.mem_ker,LinearMap.sub_apply,
    End.one_apply,sub_eq_zero,End.mem_eigenspace_iff,reverseWord,map_mul B.ρ (T c l)⁻¹,End.mul_apply]
  apply and_congr_right
  intro h
  have t : R v = a • v := End.mem_eigenspace_iff.mp h
  constructor
  · intro fix
    rw [fix]
    have eq := B.ρ.inv_self_apply (T c l) v
    rw [t,map_smul] at eq
    exact ((inv_smul_eq_iff₀ ne).mpr eq.symm).symm
  intro fix
  have eq := congrArg R fix
  rw [B.ρ.self_inv_apply,map_smul,t,inv_smul_smul₀ ne] at eq
  exact eq

variable {B} [FiniteDimensional ℂ B] {b : cocycles₁ B} {x : S → B}
    (w : WindowWitness B b x) (six : 6 ≤ S.card) (pq : Gap p q) (qc : Gap q c)
    (first : ∀ i : S, p ≤ i) (last : ∀ i : S, i ≤ l)

private theorem sum_lower (J : Finset S) (f g : S → ℕ) (k d m x y : ℕ)
    (card : J.card = m) (le : ∀ j ∈ J, d ≤ g j)
    (bound : x + ∑ j ∈ J, (f j + k * g j) ≤ y) :
    x + ∑ j ∈ J, f j + m * (k*d) ≤ y := by
  rw [Finset.sum_add_distrib,← add_assoc] at bound
  have h := Finset.sum_le_sum (s := J) (f := fun _ => k*d) (g := fun j => k*g j)
    (fun j hj => Nat.mul_le_mul_left k (le j hj))
  rw [Finset.sum_const,smul_eq_mul,card] at h
  exact (Nat.add_le_add_left h _).trans bound

include w six pq qc first last

theorem exchange_sector_rank (a : ℂ) :
    sectorBase B l p q c a + (S.card - 4) *
      (finrank ℂ (invisible B) * finrank ℂ (sectorMaps B l p q c a)) ≤
      finrank ℂ (exchangeSector B l p q c a) := by
  have lp : CyclicGap l p := .inr ⟨(pq.lt.trans qc.lt).trans_le (last c),fun i => ⟨first i,last i⟩⟩
  have cl : c < l := lt_of_le_of_ne (last c)
    (CyclicGap.three w.size lp (.inl pq) (.inl qc)).symm
  let : (N).Normal := packet_normal w.ok pq w.level
  have irr := w.irr
  have ss : (part B N).IsSemisimpleRepresentation := normal_restriction B.ρ N inferInstance
  have bound := slice_bound (M := Dρ) (tailSector B l c a) w.ok w.size w.level w.irr pq qc first last
    (canLift_of_semisimple (part B N) ss) c (interiorRows l p q c)
  unfold exchangeSector sectorBase
  rw [← sector_endpoints w six pq qc first last]
  exact sum_lower (interiorRows l p q c)
    (sliceLoss Dρ (tailSector B l c a) p q c)
    (fun j => finrank ℂ (sliceMaps B Dρ (tailSector B l c a) l p q c c j))
    _ _ _ _ _ (interior_card pq qc cl)
    (fun _ hj => Submodule.finrank_mono (sector_in_slice B pq qc cl a hj)) bound

theorem sector_bounds : SectorBounds B l p q c := by
  let := Defect.finite B w.ok w.size w.level w.irr
  have pos : 0 < finrank ℂ (invisible B) := Submodule.one_le_finrank_iff.mpr (missed w)
  intro a
  exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ pos)) _)
    (exchange_sector_rank w six pq qc first last a)

end CatLib.Frobenius.External.Chord.PacketTest
