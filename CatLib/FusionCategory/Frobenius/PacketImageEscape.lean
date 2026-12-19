/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:01:14 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketImageDeficit

/-! # Iterated escape from each motion image -/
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

variable {W : Type} [AddCommGroup W] [Module ℂ W]
    (A : Finset S) (M : S → End ℂ W) (X : Submodule ℂ W)

/-- Test whether every product of at most k active matrices keeps a vector in X. -/
def trapped : ℕ → Submodule ℂ W
  | 0 => X
  | k+1 => trapped k ⊓ ⨅ i ∈ A, (trapped k).comap (M i)

theorem trapped_le (k : ℕ) : trapped A M X k ≤ X := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact inf_le_left.trans ih

theorem trapped_count [FiniteDimensional ℂ W]
    (no : ∀ L : Submodule ℂ W, (∀ i ∈ A, ∀ v ∈ L, M i v ∈ L) → L ≤ X → L = ⊥)
    (k : ℕ) (ne : trapped A M X k ≠ ⊥) :
    finrank ℂ (trapped A M X k) + k ≤ finrank ℂ X := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have lt : trapped A M X (k+1) < trapped A M X k := by
      refine lt_of_le_not_ge inf_le_left (fun le => ne ?_)
      have e : trapped A M X k = ⊥ := by
        refine no _ ?_ (trapped_le A M X k)
        intro i hi v hv
        exact (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp (le hv).2 i) hi
      exact le_antisymm (inf_le_left.trans e.le) bot_le
    have := Submodule.finrank_lt_finrank_of_lt lt
    have := ih (fun h => (not_lt_of_ge (h.le.trans bot_le)) lt)
    omega

theorem trapped_zero [FiniteDimensional ℂ W]
    (no : ∀ L : Submodule ℂ W, (∀ i ∈ A, ∀ v ∈ L, M i v ∈ L) → L ≤ X → L = ⊥) :
    trapped A M X (finrank ℂ X) = ⊥ := by
  by_contra ne
  have := trapped_count A M X no _ ne
  have := Submodule.one_le_finrank_iff.mpr ne
  omega

/-- A nonzero component in any one of the motion images can be moved
outside it by at most the dimension of the image many active letters. -/
theorem escape_image {B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)}
    [FiniteDimensional ℂ B] {b : cocycles₁ B} {x : S → B}
    (w : WindowWitness B b x) (pq : Gap p q) {i : S} (hi : i ∈ active p q) :
    let Y := LinearMap.range (B.ρ (packetStep n r p q i) - 1)
    trapped (active p q) (fun j => B.ρ (packetStep n r p q j)) Y (finrank ℂ Y) = ⊥ := by
  intro Y
  exact trapped_zero _ _ _ (fun L stable => no_stable_image w pq L stable hi)


end CatLib.Frobenius.External.Chord.PacketTest
