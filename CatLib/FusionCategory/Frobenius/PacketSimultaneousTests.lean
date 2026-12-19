/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:29:17 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketPairedBounds

/-! # Detection on all packet subrepresentations by simultaneous rank bounds -/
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

variable [FiniteDimensional ℂ B]

def SimultaneousTests (k : ℕ) : Prop :=
  ∀ p q : S, Gap p q → ∀ U : Subrepresentation (part B (packet (n := n) r p q)),
    let M := matrices B p q U
    let t := k * finrank ℂ (intertwining B p q M)
    PairedBounds M p q t ∧ (∀ c : S, Gap q c → (∀ j : S, p ≤ j) → FirstBounds M p q t)

variable {B} {b : cocycles₁ B} {x : S → B}

theorem simultaneous_tests (w : WindowWitness B b x) {k : ℕ}
    (le : k ≤ finrank ℂ (invisible B)) : SimultaneousTests B k := by
  intro p q pq U M t
  have sz : 3 ≤ (active p q).card := by
    have := w.size
    rw [active_card pq.lt.ne]
    omega
  have top := sum_top w pq U
  constructor
  · apply paired_bounds M sz top
    intro i hi
    exact (Nat.mul_le_mul_right _ le).trans (freedom_bound w.ok w.size w.level w.irr pq hi
      (lift_inside w.ok w.level w.irr pq U))
  intro c qc first
  exact first_bounds M sz top ((Nat.mul_le_mul_right _ le).trans
    (weighted_loss w.ok w.size w.level w.irr pq qc first U))

theorem simultaneous_one (w : WindowWitness B b x) : SimultaneousTests B 1 := by
  let := Defect.finite B w.ok w.size w.level w.irr
  exact simultaneous_tests w (Submodule.one_le_finrank_iff.mpr (missed w))

theorem detect_simultaneous (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (hr : 0 < r) (irr : B.ρ.IsIrreducible) (fail : ¬ SimultaneousTests B 1) :
    JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B := by
  intro b loc
  by_contra bad
  choose x hx using omitted B b ok size loc
  have w : WindowWitness B b x := ⟨hr,ok,size,irr,loc,bad,hx⟩
  exact fail (simultaneous_one w)

theorem detect_supported (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (hr : 0 < r) (irr : B.ρ.IsIrreducible) (pq : Gap p q)
    (U : Subrepresentation (part B N)) {J : Finset S} (sub : J ⊆ active p q)
    (ne : J.Nonempty) (small : let M := matrices B p q U
      finrank ℂ ↥(rowFixed M (active p q \ J) ⊓ centeredPreimage M p q) <
        (J.card - 1) * finrank ℂ (intertwining B p q M) + shiftSum M p q J +
          finrank ℂ (rowFixed M (active p q))) :
    JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B := by
  apply detect_simultaneous ok size hr irr
  intro h
  have le := (h p q pq U).1.supported J sub ne
  rw [one_mul] at le
  exact small.not_ge le

theorem detect_pairs (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (hr : 0 < r) (irr : B.ρ.IsIrreducible) (pq : Gap p q) (qc : Gap q c)
    (first : ∀ j : S, p ≤ j) (U : Subrepresentation (part B N))
    (small : let M := matrices B p q U
      finrank ℂ (pairSpace M p q) + finrank ℂ (commonRanges M p q) <
        (active p q).card * finrank ℂ (intertwining B p q M) + adjustmentCount M p q) :
    JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B := by
  apply detect_simultaneous ok size hr irr
  intro h
  have le := ((h p q pq U).2 c qc first).pairs
  rw [one_mul] at le
  exact small.not_ge le


end CatLib.Frobenius.External.Chord.PacketTest
