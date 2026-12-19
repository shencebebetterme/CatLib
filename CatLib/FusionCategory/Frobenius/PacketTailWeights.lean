/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:06:46 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketAction
public import CatLib.FusionCategory.Frobenius.PacketWeightSum

/-! # Recover the conjugation weights from the action on tail-fixed vectors -/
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



local notation "F" => commutant B p q
local notation "R" => T c l
local notation "G" => orderedMoving (n := n) r 1 S

variable {B} [FiniteDimensional ℂ B] {b : cocycles₁ B} {x : S → B}
    (w : WindowWitness B b x) (pq : Gap p q) (qc : Gap q c)
    (first : ∀ i : S, p ≤ i) (last : ∀ i : S, i ≤ l)

omit [FiniteDimensional ℂ B] in
theorem conjugate_fixed (norm : (N).Normal) (f : F) (v : B) (hv : B.ρ R v = v) :
    (packetAction B p q norm R f).val v = B.ρ R (f.val v) := by
  have eq := B.ρ.inv_self_apply R v
  rw [hv] at eq
  change B.ρ R (f.val (B.ρ (R)⁻¹ v)) = _
  rw [eq]

include w pq qc first last

theorem sector_separates (f : F) (kill : ∀ v : B, B.ρ R v = v → f.val v = 0) : f = 0 := by
  have le : crossingValues B l p q c ≤ fixed B p q :=
    le_trans ((crossing_images B w.ok pq qc l).trans (inf_le_left.trans le_sup_left))
      (image_sum_le B w.ok pq qc first last)
  have top : LinearMap.ker f.val = ⊤ := by
    apply fills_shared w pq qc first last
    · intro v hv
      exact kill v (le hv c l (pq.lt.trans qc.lt).ne' ((pq.lt.trans qc.lt).trans_le (last c)).ne'
        qc.lt.ne' (qc.lt.trans_le (last c)).ne')
    intro i v hv
    change f.val (B.ρ (D i) v) = 0
    rw [f.property i,show f.val v = 0 from hv,map_zero]
  exact Subtype.ext (LinearMap.ker_eq_top.mp top)

theorem sector_as_weight (norm : (N).Normal) (a : ℂ) :
    sectorMaps B l p q c a = End.eigenspace (packetAction B p q norm R) a := by
  ext f
  rw [End.mem_eigenspace_iff]
  constructor
  · intro hf
    change ∀ v : B, B.ρ R v = v → f.val v ∈ tailSector B l c a at hf
    apply sub_eq_zero.mp
    apply sector_separates w pq qc first last
    intro v hv
    change (packetAction B p q norm R f).val v - a • f.val v = 0
    rw [conjugate_fixed norm f v hv]
    exact sub_eq_zero.mpr (End.mem_eigenspace_iff.mp (hf v hv))
  intro h v hv
  apply End.mem_eigenspace_iff.mpr
  rw [← conjugate_fixed norm f v hv,h]
  rfl

theorem sector_reciprocal (a : ℂ) :
    finrank ℂ (sectorMaps B l p q c a) = finrank ℂ (sectorMaps B l p q c a⁻¹) := by
  have norm := packet_normal w.ok pq w.level
  have per : packetAction B p q norm R ^ r = 1 := by rw [← map_pow,both_period w.ok,map_one]
  rw [sector_as_weight w pq qc first last norm,sector_as_weight w pq qc first last norm]
  exact reciprocal_rank _ (packetPair B p q) (packet_pair_perfect B w.irr norm)
    (packet_pair_invariant B norm R) (periodic_semisimple _ w.level per) a

theorem sector_total :
    (∑ a ∈ Polynomial.nthRootsFinset r (1 : ℂ), finrank ℂ (sectorMaps B l p q c a)) =
      finrank ℂ (commutant B p q) := by
  have norm := packet_normal w.ok pq w.level
  have per : packetAction B p q norm R ^ r = 1 := by rw [← map_pow,both_period w.ok,map_one]
  refine Eq.trans ?_ (periodic_rank _ w.level per)
  apply Finset.sum_congr rfl
  intro a _
  rw [sector_as_weight w pq qc first last norm a]

end CatLib.Frobenius.External.Chord.PacketTest
