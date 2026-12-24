/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 11:59:00 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketChainTargets

/-! # Bounding boundary kernels by all chains of overlapping intervals -/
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

variable {B} (pq : Gap p q) (first : ∀ j : S, p ≤ j)
include pq first

theorem active_after {i : S} (hi : i ∈ active p q) : q < i := by
  simp only [active,Finset.mem_erase] at hi
  have := pq.out i
  have := first i
  grind

variable [FiniteDimensional ℂ B] [FiniteDimensional ℂ W]
    (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (hr : 0 < r) (irr : B.ρ.IsIrreducible) (qc : Gap q c)
    {L : List S} (later : ∀ x ∈ L, q < x) (sorted : L.Pairwise (· ≤ ·))
include ok size hr irr qc later sorted

theorem chain_rank (M : S → End ℂ W) :
    finrank ℂ (invisible B) * finrank ℂ (intertwining B p q M) ≤
      finrank ℂ (chainValues M (active p q) (active p q) L) := by
  have valid := endpoints_valid later
  refine target_rank ok size hr irr pq qc first (wordTransport ok hr pq first valid B M)
    (word_injective ok hr pq first valid) _ ?_
  intro f u hu
  exact chain_mem ok pq f (active p q) (fun _ => active_after pq first) later sorted hu

theorem recut_chain_rank {K : List (S × S)} (valid : validCuts q K) (M : S → End ℂ W) :
    finrank ℂ (invisible B) * finrank ℂ (intertwining B p q M) ≤
      finrank ℂ (chainValues (recuts r M K) (active p q) (active p q) L) :=
  (Nat.mul_le_mul_left _ (word_multiplicity (B := B) ok hr pq first valid M)).trans
    (chain_rank pq first ok size hr irr qc later sorted _)

end CatLib.Frobenius.External.Chord.PacketTest
