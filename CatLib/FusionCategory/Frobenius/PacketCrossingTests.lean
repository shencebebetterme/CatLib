/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:14:34 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketCommutator

/-! # Necessary crossing and multiplicity tests on the first packet -/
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


structure CrossingTests (l p q c : S) : Prop where
  excess : finrank ℂ (jointFixed B l p q c) < finrank ℂ (productFixed B l p q c)
  cost : 6 ≤ S.card →
    finrank ℂ (fixed B p p) + finrank ℂ (fixed B q q) + 3 +
      2 * finrank ℂ (jointFixed B l p q c) + finrank ℂ (imageSum B l p q c) ≤
      2 * finrank ℂ (fixed B p q)
  overlap : 6 ≤ S.card →
    finrank ℂ (fixed B p p) + finrank ℂ (fixed B q q) + 2 +
      finrank ℂ (jointFixed B l p q c) + overlapLoss B l p q c ≤ finrank ℂ (fixed B p q)
  tight : 6 ≤ S.card → smallTail B l p q c →
    UnboundedCrossing B l p q c ∧ sharedValues B l p q c = overlapValues B l p q c ∧
      finrank ℂ (refined B p q c l) = finrank ℂ (fixed B p p) + 1 ∧
      finrank ℂ (refined B q p l c) = finrank ℂ (fixed B q q) + 1
  shear : 6 ≤ S.card → finrank ℂ (fixed B p q) ≤ finrank ℂ (jointFixed B l p q c) + 2 →
    HasShear B l p q c
  simple : ∀ U : Subrepresentation (part B (packet (n := n) r p q)), IsAtom U →
    finrank ℂ (intertwining B p q (matrices B p q U)) ≤
      finrank ℂ (sharedSpan B l p q c (matrices B p q U))
  maps : finrank ℂ (commutant B p q) ≤
    finrank ℂ (sharedSpan B l p q c (fun i => B.ρ (packetStep n r p q i)))

theorem crossing_tests [FiniteDimensional ℂ B] {b : cocycles₁ B} {x : S → B}
    (w : WindowWitness B b x) (pq : Gap p q) (qc : Gap q c)
    (first : ∀ i : S, p ≤ i) (last : ∀ i : S, i ≤ l) : CrossingTests B l p q c := by
  let := Defect.finite B w.ok w.size w.level w.irr
  have pos : 0 < finrank ℂ (invisible B) := Submodule.one_le_finrank_iff.mpr (missed w)
  constructor
  · have := product_bound w.ok w.size w.level w.irr pq qc first last
    omega
  · intro size
    have := triple_bound w size pq qc first last
    omega
  · intro size
    have := overlap_lower pq qc first last w size
    omega
  · intro size small
    obtain ⟨_,a,d,e⟩ := tight_equalities w size pq qc first last small
    exact ⟨tight_unbounded w size pq qc first last small,e,a,d⟩
  · exact fun size => crossing_shear w size pq qc first last
  · intro U atom
    exact (Nat.le_mul_of_pos_left _ pos).trans (shared_bound w.ok w.size w.level w.irr
      pq qc first last (canLift_of_onto (onto_simple U atom)))
  let : (N).Normal := packet_normal w.ok pq w.level
  have irr := w.irr
  have ss : (part B N).IsSemisimpleRepresentation := normal_restriction B.ρ N inferInstance
  exact (Nat.le_mul_of_pos_left _ pos).trans (shared_bound w.ok w.size w.level w.irr
    pq qc first last (canLift_of_semisimple (part B N) ss))

end CatLib.Frobenius.External.Chord.PacketTest
