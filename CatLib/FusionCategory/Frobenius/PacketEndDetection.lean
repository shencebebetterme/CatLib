/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 12:07:23 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketEndEscape

/-! # Tests using only the outermost motions in a small constituent -/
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

variable {B} [FiniteDimensional ℂ B]
    (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card) (hr : 0 < r) (irr : B.ρ.IsIrreducible)
    (pq : Gap p q) (qc : Gap q c) (first : ∀ z : S, p ≤ z)
    (U : Subrepresentation (part B (packet (n := n) r p q))) (ne : U ≠ ⊥)
local notation "A" => active p q
local notation "F" => matrices B p q U
local notation "I" => intersection p q (matrices B p q U)
local notation "d₀" => finrank ℂ (intertwining B p q (matrices B p q U))
include ok size hr irr pq qc first ne

theorem detect_end_invariance
    (stable : ∀ j ∈ active p q, nearEnd A (imageExcess F A d₀) j → ∀ v ∈ I, F j v ∈ I) :
    JointOn (fun g : OrderedFace n S => (g.cut r).subtype) B := by
  intro b loc
  by_contra fail
  choose x hx using omitted B b ok size loc
  have w : WindowWitness B b x := ⟨hr,ok,size,irr,loc,fail,hx⟩
  obtain ⟨j,hj,endj,v,hv,out⟩ := escape_near_end w pq qc first U ne
  exact out (stable j hj endj v hv)

theorem detect_minimal_ends (small : finrank ℂ U.toSubmodule ≤ S.card - 2)
    (stable : ∀ j ∈ active p q, nearEnd A 1 j → ∀ v ∈ I, F j v ∈ I) :
    JointOn (fun g : OrderedFace n S => (g.cut r).subtype) B := by
  intro b loc
  by_contra fail
  choose x hx using omitted B b ok size loc
  have w : WindowWitness B b x := ⟨hr,ok,size,irr,loc,fail,hx⟩
  have le := minimal_excess w pq qc first U ne small
  obtain ⟨j,hj,endj,v,hv,out⟩ := escape_near_end w pq qc first U ne
  apply out
  apply stable j hj _ v hv
  unfold nearEnd at *
  omega

theorem detect_end_quadratics (small : finrank ℂ U.toSubmodule ≤ S.card - 2)
    (quad : ∀ j ∈ active p q, nearEnd A 1 j → ∃ a : ℂ, quadraticPart (F j) a = 0) :
    JointOn (fun g : OrderedFace n S => (g.cut r).subtype) B := by
  apply detect_minimal_ends ok size hr irr pq qc first U ne small
  intro j hj endj v hv
  obtain ⟨a,eq⟩ := quad j hj endj
  have e : F j v = a • v := by
    obtain ⟨z,rfl⟩ := intersection_le_row hj hv
    exact sub_eq_zero.mp (DFunLike.congr_fun eq z)
  rw [e]
  exact Submodule.smul_mem _ _ hv

end CatLib.Frobenius.External.Chord.PacketTest
