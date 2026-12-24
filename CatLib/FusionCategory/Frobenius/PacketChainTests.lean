/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 11:59:38 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketChainRank

/-! # Boundary detection by cutting an ordered packet into overlapping intervals -/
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

def ChainTests : Prop :=
  ∀ p q c : S, Gap p q → Gap q c → (∀ j : S, p ≤ j) →
    ∀ (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (M : S → End ℂ W)
      (L : List S), (∀ x ∈ L, q < x) → L.Pairwise (· ≤ ·) →
        finrank ℂ (intertwining B p q M) ≤
          finrank ℂ (chainValues M (active p q) (active p q) L)

variable {B} {b : cocycles₁ B} {x : S → B}

theorem chain_tests (w : WindowWitness B b x) : ChainTests B := by
  let := Defect.finite B w.ok w.size w.level w.irr
  have pos : 0 < finrank ℂ (invisible B) := Submodule.one_le_finrank_iff.mpr (missed w)
  intro p q c pq qc first W _ _ _ M L later sorted
  exact (Nat.le_mul_of_pos_left _ pos).trans
    (chain_rank pq first w.ok w.size w.level w.irr qc later sorted M)

variable (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (hr : 0 < r) (irr : B.ρ.IsIrreducible)
include ok size hr irr

theorem detect_chain_failure (h : ¬ ChainTests B) :
    JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B := by
  intro b loc
  by_contra fail
  choose x hx using omitted B b ok size loc
  have w : WindowWitness B b x := ⟨hr,ok,size,irr,loc,fail,hx⟩
  exact h (chain_tests w)

variable (pq : Gap p q) (qc : Gap q c) (first : ∀ j : S, p ≤ j)
    [FiniteDimensional ℂ W]
include pq qc first

theorem detect_chain {L : List S} (later : ∀ x ∈ L, q < x) (sorted : L.Pairwise (· ≤ ·))
    (f : intertwining B p q M) (ne : f ≠ 0)
    (empty : chainValues M (active p q) (active p q) L = ⊥) :
    JointOn (fun g : OrderedFace n S => (g.cut r).subtype) B := by
  apply detect_chain_failure ok size hr irr
  intro h
  have le := h p q c pq qc first W M L later sorted
  rw [empty,finrank_bot] at le
  have nz : intertwining B p q M ≠ ⊥ := by
    intro zero
    apply ne
    apply Subtype.ext
    exact (show intertwining B p q M ≤ ⊥ from zero.le) f.property
  exact (Nat.not_succ_le_zero 0) ((Submodule.one_le_finrank_iff.mpr nz).trans le)

end CatLib.Frobenius.External.Chord.PacketTest
