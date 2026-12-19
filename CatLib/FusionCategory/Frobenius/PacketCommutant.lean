/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:09:59 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketLift
public import CatLib.FusionCategory.Frobenius.PacketQuotients

/-! # A packet criterion without decomposing the coefficient representation -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {n r : ℕ} {S : Finset ℕ}
    {p q : S} (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "D" => packetStep (S := S) n r p q
local notation "N" => packet (n := n) r p q

open Defect

/-- Linear maps commuting with the packet generators. -/
def commutant (p q : S) := intertwining B p q (fun i => B.ρ (packetStep n r p q i))

def EnoughValues : Prop :=
  ∀ p q c : S, Gap p q → Gap q c → (∀ i : S, p ≤ i) →
    finrank ℂ (commutant B p q) + finrank ℂ (allValues B p q) ≤
      finrank ℂ (localValues B p q)

variable [FiniteDimensional ℂ B] (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (hr : 0 < r) (irr : B.ρ.IsIrreducible)
    (pq : Gap p q) {c : S} (qc : Gap q c) (first : ∀ i : S, p ≤ i)

include ok size hr irr pq qc first

theorem semisimple_bound {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (T : Representation ℂ N W) (ss : T.IsSemisimpleRepresentation) :
    let M := fun i : S => T ⟨D i,motion_mem i⟩
    finrank ℂ (invisible B) * finrank ℂ (intertwining B p q M) +
      finrank ℂ (testValues M (active p q)) ≤ finrank ℂ (deletedValues p q M) :=
  bound_of_lift ok size hr irr pq qc first (canLift_of_semisimple T ss)

theorem commutant_bound :
    finrank ℂ (invisible B) * finrank ℂ (commutant B p q) + finrank ℂ (allValues B p q) ≤
      finrank ℂ (localValues B p q) := by
  let : (N).Normal := packet_normal ok pq hr
  have ss : (part B N).IsSemisimpleRepresentation := normal_restriction B.ρ N inferInstance
  exact semisimple_bound B ok size hr irr pq qc first (part B N) ss

omit pq qc first in
theorem enough_values (ne : invisible B ≠ ⊥) : EnoughValues B := by
  let := Defect.finite B ok size hr irr
  have pos : 0 < finrank ℂ (invisible B) := Submodule.one_le_finrank_iff.mpr ne
  intro i j k ij jk start
  exact (Nat.add_le_add_right (Nat.le_mul_of_pos_left _ pos) _).trans
    (commutant_bound B ok size hr irr ij jk start)

theorem detect_commutant
    (small : finrank ℂ (localValues B p q) < finrank ℂ (commutant B p q) +
      finrank ℂ (allValues B p q)) :
    JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B := by
  intro a loc
  by_contra fail
  have ne : invisible B ≠ ⊥ := by
    intro e
    have h := (invisible_iff B a).mpr loc
    rw [e,Submodule.mem_bot] at h
    exact fail h
  exact small.not_ge (enough_values B ok size hr irr ne p q c pq qc first)

end CatLib.Frobenius.External.Chord.PacketTest
