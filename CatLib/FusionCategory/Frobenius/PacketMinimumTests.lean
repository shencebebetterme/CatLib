/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 12:28:39 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketStrictMinimum

/-! # Detecting a boundary class through a first packet of dimension at most the number of active marks -/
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


variable [FiniteDimensional ℂ B]

def LargeFirst : Prop :=
  7 ≤ S.card → ∀ p q c : S, Gap p q → Gap q c → (∀ j : S, p ≤ j) →
    ∀ U : Subrepresentation (part B (packet (n := n) r p q)), U ≠ ⊥ →
      S.card - 1 ≤ finrank ℂ U.toSubmodule

variable {B} {b : cocycles₁ B} {x : S → B}

theorem large_first (w : WindowWitness B b x) : LargeFirst B := by
  intro seven p q c pq qc first U ne
  have pos := multiplicity_pos w (.inl pq) U ne
  obtain ⟨f,mem,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.one_le_finrank_iff.mp pos)
  have t := Extremal.strict_minimum w pq qc first seven
    (⟨f,mem⟩ : intertwining B p q (matrices B p q U)) (fun e => nz (congrArg Subtype.val e))
  omega

theorem detect_minimum (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (hr : 0 < r) (irr : B.ρ.IsIrreducible) (h : ¬ LargeFirst B) :
    JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B := by
  intro b loc
  by_contra fail
  choose x hx using omitted B b ok size loc
  have w : WindowWitness B b x := ⟨hr,ok,size,irr,loc,fail,hx⟩
  exact h (large_first w)

end CatLib.Frobenius.External.Chord.PacketTest
