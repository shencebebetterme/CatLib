/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 11:58:38 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketIntervals
public import CatLib.FusionCategory.Frobenius.PacketEndpointWord

/-! # Common targets in all intervals of a sorted chain -/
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

local notation "E" => endpointProduct n r p
local notation "R" => (fun i : S => B.ρ (D i))
variable {B} (ok : S ⊆ Finset.Icc 1 n) (pq : Gap p q)
include ok pq

theorem chain_mem (f : intertwining B p q M) (A : Finset S) {J : Finset S}
    (after : ∀ j ∈ J, q < j) {L : List S} (later : ∀ x ∈ L, q < x)
    (sorted : L.Pairwise (· ≤ ·)) {u : B} (h : u ∈ intervalValues R A J) :
    f.val (B.ρ (E L) u) ∈ chainValues M A J L := by
  induction L generalizing J u with
  | nil =>
    rw [show E [] = 1 from rfl,map_one,End.one_apply,chainValues]
    exact interval_map h (Finset.Subset.refl _) f.val (fun i _ => f.property i)
  | cons x L ih =>
    have qx := later x (by simp)
    obtain ⟨le,rest⟩ := List.pairwise_cons.mp sorted
    rw [chainValues]
    constructor
    · let F := f.val.comp (B.ρ (E (x::L)))
      apply interval_map h (Finset.filter_subset (· ≤ x) J) F
      intro i hi v
      obtain ⟨mem,ix⟩ := Finset.mem_filter.mp hi
      have comm : Commute (E (x::L)) (D i) := by
        apply endpoints_left ok pq (after i mem)
        intro y hy
        rcases List.mem_cons.mp hy with rfl|m
        · exact ix
        exact ix.trans (le y m)
      change f.val (B.ρ (E (x::L)) (B.ρ (D i) v)) = _
      rw [← End.mul_apply,← map_mul,comm.eq,map_mul,End.mul_apply,f.property i]
      rfl
    have h' : B.ρ (T x q) u ∈ intervalValues R A (J.filter (x ≤ ·)) := by
      apply interval_map h (Finset.filter_subset _ J) (B.ρ (T x q))
      intro i hi v
      have comm : Commute (T x q) (D i) := endpoint_right ok pq qx (Finset.mem_filter.mp hi).2
      rw [← End.mul_apply,← map_mul,comm.eq,map_mul,End.mul_apply]
    have m := ih (fun j hj => after j (Finset.mem_filter.mp hj).1)
      (fun y hy => later y (List.mem_cons_of_mem _ hy)) rest h'
    rw [endpoints_factor ok pq qx le,map_mul,map_mul,End.mul_apply,End.mul_apply,f.property x]
    exact ⟨_,m,rfl⟩

end CatLib.Frobenius.External.Chord.PacketTest
