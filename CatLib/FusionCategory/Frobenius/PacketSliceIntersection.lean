/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:57:59 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketSectorRank
public import CatLib.FusionCategory.Frobenius.PacketStationary

/-! # Cost of independent omissions in simultaneous fixed spaces -/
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

variable {B} [FiniteDimensional ℂ B] {b : cocycles₁ B} {x : S → B}
    (w : WindowWitness B b x) (six : 6 ≤ S.card) (pq : Gap p q) (qc : Gap q c)
    (first : ∀ i : S, p ≤ i) (last : ∀ i : S, i ≤ l) (a : ℂ)

local notation "Y" => slice Dρ (tailSector B l c a) p q c
local notation "A" => (B.ρ (D c) - 1)

include w pq in
theorem slice_faithful (H : Submodule ℂ B) :
    Function.Injective ((A).comp (slice Dρ H p q c ∅).subtype) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have hc : B.ρ (D c) v.val = v.val := sub_eq_zero.mp hv
  have fix (i : S) : B.ρ (D i) v.val = v.val := by
    by_cases off : i = p ∨ i = q
    · have eq := difference b (D i) v.val 0
      rw [inactive w pq i off,inactive w pq i off,sub_zero] at eq
      exact eq.symm
    exact (((mem_slice Dρ H).mp v.property).2 i (by simp [active,(not_or.mp off).1,
      (not_or.mp off).2]) (by simp)).trans hc
  have zero := packet_fixed B w.level w.ok w.size w.irr b w.localize w.fail pq
    (v.val,0) rfl (by
      intro i
      change (B.ρ (D i) v.val - (0 : ℂ) • b (D i),(0 : ℂ)) = (v.val,0)
      rw [zero_smul,sub_zero,fix])
  exact Subtype.ext (congrArg Prod.fst zero)

include w pq qc first last in
theorem slice_intersection (cl : c < l) {i j : S} (hi : i ∈ interiorRows l p q c)
    (hj : j ∈ interiorRows l p q c) :
    finrank ℂ (Y ∅) + finrank ℂ (invisible B) * finrank ℂ (sectorMaps B l p q c a) ≤
      finrank ℂ ↥((Y {i}).map A ⊓ (Y {j}).map A) := by
  let Z := (Y {i}).map A ⊓ (Y {j}).map A
  let C := allValues B p q
  let F := sectorMaps B l p q c a
  let : (N).Normal := packet_normal w.ok pq w.level
  have irr := w.irr
  have ss : (part B N).IsSemisimpleRepresentation := normal_restriction B.ρ N inferInstance
  have lower : finrank ℂ (invisible B) * finrank ℂ F ≤ finrank ℂ (Z.map C.mkQ) := by
    apply shared_rank (M := Dρ) (X := ↥F) w.ok w.size w.level w.irr pq qc first last
      (canLift_of_semisimple (part B N) ss) F.subtype F.subtype_injective
    intro f u hu
    exact ⟨f.val.val u,⟨sector_values B pq qc cl a hi f.val f.property u hu,
      sector_values B pq qc cl a hj f.val f.property u hu⟩,rfl⟩
  have into (v : Y ∅) : A v.val ∈ Z ⊓ LinearMap.ker C.mkQ := by
    have keep (s : S) : A v.val ∈ (Y {s}).map A :=
      ⟨_,slice_mono _ _ _ (Finset.empty_subset _) v.property,rfl⟩
    exact ⟨⟨keep i,keep j⟩,(empty_le_sliceKernel Dρ (tailSector B l c a) p q c i v.property).2⟩
  let G := ((A).comp (Y ∅).subtype).codRestrict _ into
  have inj : Function.Injective G := fun _ _ h =>
    slice_faithful (c := c) w pq (tailSector B l c a) (congrArg Subtype.val h)
  have dim := LinearMap.finrank_le_finrank_of_injective inj
  change _ ≤ finrank ℂ Z
  rw [← slice_dim Z C.mkQ,add_comm]
  exact Nat.add_le_add lower dim

end CatLib.Frobenius.External.Chord.PacketTest
