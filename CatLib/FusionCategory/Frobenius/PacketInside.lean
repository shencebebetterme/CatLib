/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:05:20 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketCenteredWeight
public import CatLib.FusionCategory.Frobenius.PacketImageEscape
public import CatLib.FusionCategory.Frobenius.PacketCenteredBound

/-! # Weighted quadratic tests for all packet subrepresentations -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {n r : ℕ} {S : Finset ℕ}
    {p q c : S} (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "D" => packetStep (S := S) n r p q
local notation "N" => packet (n := n) r p q
local notation "T" => bothEnds (S := S) n r
open Defect
local notation "G" => orderedMoving (n := n) r 1 S

variable {B} [FiniteDimensional ℂ B] (ok : S ⊆ Finset.Icc 1 n)
    (size : 5 ≤ S.card) (hr : 0 < r) (irr : B.ρ.IsIrreducible) (pq : Gap p q)

include ok hr irr pq in
theorem lift_inside (U : Subrepresentation (part B N)) :
    CanLift B p q (matrices B p q U) := by
  let : (N).Normal := packet_normal ok pq hr
  have ss := normal_restriction B.ρ (N) (inferInstance)
  intro ι _ f ne v hv
  let g : ι → commutant B p q := fun t =>
    ⟨U.toSubmodule.subtype.comp (f t).val,fun j z =>
      congrArg U.toSubmodule.subtype ((f t).property j z)⟩
  have nz : g ≠ 0 := by
    intro zero
    apply ne
    funext t
    apply Subtype.ext
    ext z
    exact DFunLike.congr_fun (congrArg Subtype.val (congrFun zero t)) z
  have eq (z : ι → B) : aggregate g z = U.toSubmodule.subtype (aggregate f z) := by
    change (∑ t, (g t).val (z t)) = U.toSubmodule.subtype (∑ t, (f t).val (z t))
    rw [map_sum]
    rfl
  have mem (j : S) (hj : j ∈ active p q) :
      B.ρ (D j) v.val - v.val ∈ LinearMap.range (aggregate g) := by
    obtain ⟨z,hz⟩ := hv j hj
    exact ⟨z,(eq z).trans (congrArg U.toSubmodule.subtype hz)⟩
  obtain ⟨z,hz⟩ := canLift_of_semisimple (B := B) (part B N) ss g nz v.val mem
  refine ⟨z,fun j hj => Subtype.ext ?_⟩
  have h := hz j hj
  rw [eq] at h
  exact h

include ok size hr irr pq in
theorem centered_multiplicity {i : S} (hi : i ∈ active p q)
    (U : Subrepresentation (part B N)) :
    let M := matrices B p q U
    finrank ℂ (invisible B) * finrank ℂ (intertwining B p q M) +
      finrank ℂ (errorShift M p q i) ≤ finrank ℂ (intersection p q (centered M i)) :=
  centered_weight ok size hr irr pq hi (lift_inside ok hr irr pq U)

include ok size hr irr pq in
theorem first_multiplicity (qc : Gap q c) (first : ∀ i : S, p ≤ i)
    (U : Subrepresentation (part B N)) :
    let M := matrices B p q U
    finrank ℂ (invisible B) * finrank ℂ (intertwining B p q M) +
      finrank ℂ (testValues M (active p q)) ≤ finrank ℂ (intersection p q M) := by
  intro M
  refine (bound_of_lift ok size hr irr pq qc first (lift_inside ok hr irr pq U)).trans
    (Submodule.finrank_mono ?_)
  refine le_iInf fun i => le_iInf fun ip => le_iInf fun iq => ?_
  exact values_in_range M (by rw [active_card pq.lt.ne]; omega) i (by simp [active,ip,iq])


end CatLib.Frobenius.External.Chord.PacketTest
