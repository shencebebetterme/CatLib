/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:53:41 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketSliceMaps

/-! # Counting the interior omissions within one eigenspace of the tail twist -/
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



local notation "M" => (fun i => B.ρ (D i))
local notation "P" => B.ρ (T p c)
local notation "Q" => B.ρ (T q l)
local notation "R" => B.ρ (T c l)

def interiorRows (l p q c : S) := ((active p q).erase c).erase l

def tailSector (l c : S) (a : ℂ) := End.eigenspace (B.ρ (T c l)) a

/-- Only the restriction of a packet endomorphism to the fixed vectors
of the tail twist has to land in the prescribed sector. -/
def sectorMaps (l p q c : S) (a : ℂ) : Submodule ℂ (commutant B p q) where
  carrier := {f | ∀ v : B, B.ρ (T c l) v = v → f.val v ∈ tailSector B l c a}
  zero_mem' := fun _ _ => Submodule.zero_mem _
  add_mem' := fun {_ _} hf hg v hv => Submodule.add_mem _ (hf v hv) (hg v hv)
  smul_mem' := fun _ _ hf v hv => Submodule.smul_mem _ _ (hf v hv)

theorem interior_card (pq : Gap p q) (qc : Gap q c) (cl : c < l) :
    (interiorRows l p q c).card = S.card - 4 := by
  have hc : c ∈ active p q := by simp [active,qc.lt.ne',(pq.lt.trans qc.lt).ne']
  have hl : l ∈ (active p q).erase c := by
    simp [active,cl.ne',(qc.lt.trans cl).ne',(pq.lt.trans (qc.lt.trans cl)).ne']
  rw [interiorRows,Finset.card_erase_of_mem hl,Finset.card_erase_of_mem hc,active_card pq.lt.ne]
  omega

theorem sector_values (pq : Gap p q) (qc : Gap q c) (cl : c < l)
    (a : ℂ) {j : S} (hj : j ∈ interiorRows l p q c)
    (f : commutant B p q) (hf : f ∈ sectorMaps B l p q c a)
    (u : B) (hu : u ∈ sharedValues B l p q c) :
    f.val u ∈ (slice M (tailSector B l c a) p q c {j}).map (B.ρ (D c) - 1) := by
  change ∀ v : B, R v = v → f.val v ∈ tailSector B l c a at hf
  obtain ⟨v,fr⟩ := hu.1.2
  obtain ⟨jl,rem⟩ := Finset.mem_erase.mp hj
  obtain ⟨jc,mem⟩ := Finset.mem_erase.mp rem
  have hc : c ∈ active p q := by simp [active,qc.lt.ne',(pq.lt.trans qc.lt).ne']
  have hit (i : S) (hi : i ∈ active p q) (ne : i ≠ j) :
      B.ρ (D i) (f.val (v j)) - f.val (v j) = f.val u := by
    rw [← f.property i,← map_sub,fr.motion i hi j mem ne]
  refine ⟨f.val (v j),(mem_slice _ _).mpr ⟨hf _ (fr.fixed c l j qc.lt cl jc.symm jl.symm),?_⟩,?_⟩
  · intro i hi out
    exact sub_left_inj.mp ((hit i hi (by simpa using out)).trans
      (hit c hc jc.symm).symm)
  exact hit c hc jc.symm

theorem sector_in_slice (pq : Gap p q) (qc : Gap q c) (cl : c < l)
    (a : ℂ) {j : S} (hj : j ∈ interiorRows l p q c) :
    sectorMaps B l p q c a ≤ sliceMaps B M (tailSector B l c a) l p q c c j := by
  intro f hf u hu
  obtain ⟨v,mem,h⟩ := sector_values B pq qc cl a hj f hf u hu
  exact ⟨v,mem,congrArg (allValues B p q).mkQ h⟩

variable {B} [FiniteDimensional ℂ B] {b : cocycles₁ B} {x : S → B}
    (w : WindowWitness B b x) (six : 6 ≤ S.card) (pq : Gap p q) (qc : Gap q c)
    (first : ∀ i : S, p ≤ i) (last : ∀ i : S, i ≤ l)

include w six pq qc first last in
theorem sector_endpoints (a : ℂ) :
    slice M (tailSector B l c a) p q c (interiorRows l p q c) =
      tailSector B l c a ⊓ LinearMap.ker (B.ρ (T q l * T p c) - 1) := by
  have pl := (pq.lt.trans qc.lt).trans_le (last c)
  have lp : CyclicGap l p := .inr ⟨pl,fun i => ⟨first i,last i⟩⟩
  have hl : l ∈ active p q := by simp [active,pl.ne',(qc.lt.trans_le (last c)).ne']
  have left : B.ρ (D c) = P := by
    have eq := map_mul B.ρ (T q c) (T q c)⁻¹
    rw [mul_inv_cancel,map_one,side_linear w six (.inl qc),one_mul] at eq
    rw [packetStep,both_swap n r c p,both_swap n r c q,map_mul,← eq,mul_one]
  have right : B.ρ (D l) = B.ρ (T q l)⁻¹ := by
    rw [packetStep,both_swap n r l q,map_mul,side_linear w six lp,one_mul]
  ext v
  rw [mem_slice,Submodule.mem_inf,LinearMap.mem_ker,LinearMap.sub_apply,End.one_apply,
    sub_eq_zero,map_mul,End.mul_apply]
  apply and_congr_right
  intro _
  constructor
  · intro h
    have e := h l hl (by simp [interiorRows])
    change B.ρ (D l) v = B.ρ (D c) v at e
    rw [left,right] at e
    rw [← e,B.ρ.self_inv_apply]
  intro h i hi off
  have : i = l ∨ i = c := by
    simp only [interiorRows,Finset.mem_erase,hi] at off
    grind
  rcases this with rfl|rfl
  · change B.ρ (D i) v = B.ρ (D c) v
    rw [right,left]
    exact (congrArg (B.ρ (T q i)⁻¹) h).symm.trans (B.ρ.inv_self_apply _ _)
  rfl

end CatLib.Frobenius.External.Chord.PacketTest
