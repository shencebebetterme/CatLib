/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:27:23 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketErrorSpace

/-! # A single affine primitive on the whole fan at a mark -/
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

def incident (n r : ℕ) (i : S) : Subgroup (orderedMoving (n := n) r 1 S) :=
  Subgroup.closure (Set.range (bothEnds n r i))

local notation "F" => incident (S := S) n r i

theorem incident_twist (j : S) : T i j ∈ F := Subgroup.subset_closure (Set.mem_range_self j)

theorem incident_motion (p q : S) : packetStep n r p q i ∈ F :=
  (F).mul_mem (incident_twist _) ((F).inv_mem (incident_twist _))

theorem two_subgroups (i : S) : away n r i ⊔ incident n r i = ⊤ := by
  apply top_unique
  apply generated
  intro a d ad
  rw [← both_lt ad]
  by_cases h : a = i
  · rw [h]
    exact Subgroup.mem_sup_right (incident_twist _)
  by_cases e : d = i
  · rw [e,both_swap]
    exact Subgroup.mem_sup_right (incident_twist _)
  exact Subgroup.mem_sup_left (away_twist h e)

variable {B} {b : cocycles₁ B} {x : S → B} (w : WindowWitness B b x)
include w

theorem incident_point (i : S) (s : Finset S) :
    ∃ v : B, ∀ j ∈ s, transform b (T i j) v = v := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert j s _ ih =>
    obtain ⟨v,hv⟩ := ih
    obtain ⟨k,_,hk⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show ({i,j} : Finset S).card < Finset.univ.card by
        rw [Finset.card_univ,Fintype.card_coe]
        exact lt_of_le_of_lt Finset.card_le_two (lt_of_lt_of_le (by decide) w.size))
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
    have fix := away_fixes w (T i j) (away_twist (Ne.symm hk.1) (Ne.symm hk.2))
    refine ⟨around B r (T i j) (x k) v,fun a ha => ?_⟩
    rcases Finset.mem_insert.mp ha with e|h
    · subst a
      exact around_fixes (both_period w.ok _ _) fix _
    exact around_commuting w.level (touching w.ok i j a) fix (hv a h)

theorem incident_primitive (i : S) : ∃ y : B, incident n r i ≤ fixesNegative b y := by
  obtain ⟨y,hy⟩ := incident_point w i Finset.univ
  refine ⟨y,(Subgroup.closure_le _).mpr ?_⟩
  rintro _ ⟨j,rfl⟩
  have e : B.ρ (T i j) y - b (T i j) = y := hy j (Finset.mem_univ _)
  change B.ρ (T i j) y - y = b (T i j)
  calc
    _ = B.ρ (T i j) y - (B.ρ (T i j) y - b (T i j)) := congrArg (B.ρ (T i j) y - ·) e.symm
    _ = _ := by abel


end CatLib.Frobenius.External.Chord.PacketTest
