/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 12:02:18 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketPowerOverlap
public import CatLib.FusionCategory.Frobenius.PacketChainTests

/-! # Detection when an interior motion separates the two neighboring images -/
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

variable {W : Type} [AddCommGroup W] [Module ℂ W] {M : S → End ℂ W}

variable {B} [FiniteDimensional ℂ B] [FiniteDimensional ℂ W]
    (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card) (hr : 0 < r) (irr : B.ρ.IsIrreducible)
    (pq : Gap p q) (qc : Gap q c) (first : ∀ z : S, p ≤ z)
include ok size hr irr pq qc first

theorem detect_power {i j k : S} (hi : i ∈ active p q) (hj : j ∈ active p q)
    (hk : k ∈ active p q) (ij : i ≤ j) (jk : j ≤ k)
    (f : intertwining B p q M) (ne : f ≠ 0) (t : ℕ)
    (zero : powerOverlap M i j k t = ⊥) :
    JointOn (fun g : OrderedFace n S => (g.cut r).subtype) B := by
  have card : 2 ≤ (active p q).card := by rw [active_card pq.lt.ne]; omega
  have later (x : S) (hx : x ∈ List.replicate t j) : q < x := by
    rw [(List.mem_replicate.mp hx).2]
    exact active_after pq first hj
  have sorted := replicate_sorted j t
  exact detect_chain ok size hr irr pq qc first later sorted f ne
    (bot_unique ((repeated_le_overlap card hi hj hk ij jk t).trans zero.le))

theorem detect_middle {i j k : S} (hi : i ∈ active p q) (hj : j ∈ active p q)
    (hk : k ∈ active p q) (ij : i < j) (jk : j < k)
    (f : intertwining B p q M) (ne : f ≠ 0)
    (apart : ∀ v w : W, v ∈ LinearMap.range (M i - 1) → v ∈ LinearMap.range (M j - 1) →
      w ∈ LinearMap.range (M j - 1) → w ∈ LinearMap.range (M k - 1) → M j w = v → v = 0) :
    JointOn (fun g : OrderedFace n S => (g.cut r).subtype) B := by
  apply detect_power ok size hr irr pq qc first hi hj hk ij.le jk.le f ne 1
  rw [powerOverlap,pow_one]
  apply bot_unique
  rintro v ⟨⟨a,b⟩,w,⟨g,h⟩,e⟩
  exact apart v w a b g h e

end CatLib.Frobenius.External.Chord.PacketTest
