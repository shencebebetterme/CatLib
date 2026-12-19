/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:31:02 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketParameterFamily

/-! # Necessary matrix tests on an arbitrary omitted motion -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {n r : ℕ} {S : Finset ℕ}
    {p q i : S} (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "D" => packetStep (S := S) n r p q
local notation "N" => packet (n := n) r p q
local notation "T" => bothEnds (S := S) n r
open Defect
local notation "G" => orderedMoving (n := n) r 1 S
local notation "O" => away (S := S) n r i
local notation "H" => seam (S := S) n r p q i
local notation "A" => commutant B p q

local notation "J" => errorShift (fun j : S => B.ρ (D j)) p q i

structure ErrorTests (p q i : S) : Prop where
  maps : ∀ {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (M : S → End ℂ W), CanLift B p q M → ∀ U : Submodule ℂ (intertwining B p q M),
      finrank ℂ U ≤ finrank ℂ ((errorSpan B p q i M U).map (errorShift M p q i).mkQ)
  fixed : ∀ h : (packet n r p q).Normal,
    finrank ℂ (seamMaps B p q i h) ≤ finrank ℂ ((seamFixed B p q i).map
      (errorShift (fun j => B.ρ (packetStep n r p q j)) p q i).mkQ)
  words : ∀ (h : (packet n r p q).Normal) (s : Finset (seam n r p q i)) (a : seam n r p q i → ℂ),
    finrank ℂ (LinearMap.range (wordSum (packetAction B p q h) (seam n r p q i) s a)) ≤
      finrank ℂ ((LinearMap.range (wordSum B.ρ (seam n r p q i) s a)).map
        (errorShift (fun j => B.ρ (packetStep n r p q j)) p q i).mkQ)

theorem error_tests [FiniteDimensional ℂ B] {b : cocycles₁ B} {x : S → B}
    (w : WindowWitness B b x) (pq : Gap p q) (hi : i ∈ active p q) : ErrorTests B p q i := by
  let := Defect.finite B w.ok w.size w.level w.irr
  have pos : 0 < finrank ℂ (invisible B) := Submodule.one_le_finrank_iff.mpr (missed w)
  constructor
  · intro W _ _ _ M lift U
    exact (Nat.le_mul_of_pos_left _ pos).trans
      (error_span_rank w.ok w.size w.level w.irr pq hi lift U)
  · intro norm
    exact (Nat.le_mul_of_pos_left _ pos).trans
      (seam_rank w.ok w.size w.level w.irr pq hi norm)
  intro norm s a
  exact (Nat.le_mul_of_pos_left _ pos).trans
    (word_rank w.ok w.size w.level w.irr pq hi norm s a)


end CatLib.Frobenius.External.Chord.PacketTest
