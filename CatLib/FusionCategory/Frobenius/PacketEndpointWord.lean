/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 11:57:29 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketRecutWord

/-! # Factoring a sorted product of endpoint twists at a chosen mark -/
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

def endpointWord (L : List S) : List (S × S) := L.map fun x => (x,x)

theorem endpoints_valid {L : List S} (later : ∀ x ∈ L, q < x) :
    validCuts q (endpointWord L) := by
  intro a ha
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  exact ⟨later x hx,le_rfl⟩

def endpointProduct (n r : ℕ) (p : S) (L : List S) := twistProduct n r p (endpointWord L)

local notation "E" => endpointProduct n r p

theorem endpoints_cons (x : S) (L : List S) :
    endpointProduct n r p (x::L) = T x p * E L := by
  simp only [endpointProduct,endpointWord,List.map_cons,twistProduct,cutTwist,ite_true]

theorem endpoints_commute (g : G) {L : List S} (h : ∀ y ∈ L, Commute (T y p) g) :
    Commute (E L) g := by
  induction L with
  | nil => exact Commute.one_left _
  | cons y L ih =>
    rw [endpoints_cons]
    exact (h _ (by simp)).mul_left (ih fun z hz => h z (List.mem_cons_of_mem _ hz))

variable (ok : S ⊆ Finset.Icc 1 n) (pq : Gap p q)
    {i x : S} {L : List S}
include ok pq

theorem endpoints_left (qi : q < i) (left : ∀ y ∈ L, i ≤ y) :
    Commute (E L) (D i) := by
  have := pq.lt
  apply endpoints_commute
  intro y hy
  have := left y hy
  exact (commute_of_separated ok (by unfold Separated; grind)).mul_right
    (commute_of_separated ok (by unfold Separated; grind)).inv_right

theorem endpoint_right (qx : q < x) (right : x ≤ i) : Commute (T x q) (D i) := by
  have := pq.lt
  exact (commute_of_separated ok (by unfold Separated; grind)).mul_right
    (commute_of_separated ok (by unfold Separated; grind)).inv_right

theorem endpoints_factor (qx : q < x) (left : ∀ y ∈ L, x ≤ y) :
    E (x::L) = D x * E L * T x q := by
  have := pq.lt
  have e : Commute (E L) (T x q) := by
    apply endpoints_commute
    intro y hy
    have := left y hy
    exact commute_of_separated ok (by unfold Separated; grind)
  rw [endpoints_cons,mul_assoc,e.eq,← mul_assoc,packetStep,inv_mul_cancel_right]

end CatLib.Frobenius.External.Chord.PacketTest
