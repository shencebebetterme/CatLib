/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 11:42:47 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FourFrames
public import CatLib.FusionCategory.Frobenius.DiskTurns
public import CatLib.FusionCategory.Frobenius.DiskStandard

/-! # Comparing the four-point tests in different frames -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open ArtinBraid ColoredBraid Sphere Boundary groupCohomology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {I : Type*} {K : Type} {n m l j k : ℕ}
    {w : Fin n → I} (τ : K ≃ I) (r : ℕ)
    (a : Fin m → K) (b : Fin l → K) (d : Fin j → K) (e : Fin k → K)
    (o : Order w (τ ∘ joined a b d e))
    (s t : Fin 4 → ℤ)

local notation "φ" => toColored r τ a b d e o
local notation "f" => slice r τ a b d e o
local notation "x₀" => atZero a b d e
local notation "x₁" => atOne a b d e
local notation "turn" => turns_twist m l j k
local notation "word₀" => joined a b d e

def spin : Colored r w := φ ((turn s).colored word₀)

theorem spin_period : spin τ r a b d e o s ^ r = 1 := by
  let g := relabelBraid τ word₀ ((turn s).colored word₀)
  exact (o.product g (turn s)).period r w

theorem spin_central (x : Ordered r 4) : Commute (f x) (spin τ r a b d e o s) := by
  let y := (turn s).colored word₀
  have c₀ : Commute x₀ y := Subtype.ext (turns_central m l j k s).1.eq
  have c₁ : Commute x₁ y := Subtype.ext (turns_central m l j k s).2.eq
  obtain ⟨h₀,h₁⟩ := (endpoints_iff r τ a b d e o _).mp (slice_endpoints r τ a b d e o)
  have hx : x ∈ Subgroup.closure (insert (Four.zero r) (insert (Four.one r) ∅)) := by
    rw [Four.generate]; trivial
  induction hx using Subgroup.closure_induction with
  | mem _ hv =>
    rcases hv with (rfl|rfl|he)
    · rw [h₀]; exact c₀.map _
    · rw [h₁]; exact c₁.map _
    · exact he.elim
  | one => rw [map_one]; exact Commute.one_left _
  | mul _ _ _ _ hu hv => rw [map_mul]; exact hu.mul_left hv
  | inv _ _ hu => rw [map_inv]; exact hu.inv_left

local notation "S" => spin τ r a b d e o

theorem spin_frames : Four.Frames f (S s) (S t) := by
  have h : Commute ((turn s).colored word₀) ((turn t).colored word₀) :=
    Subtype.ext (turns_commute m l j k s t).eq
  exact ⟨spin_period ..,spin_period ..,h.map (φ),spin_central τ r a b d e o s,
    spin_central τ r a b d e o t⟩

def framed : Ordered r 4 →* Colored r w := (spin_frames τ r a b d e o s t).lift.exists.choose

theorem framed_endpoints :
    framed τ r a b d e o s t (Four.zero r) = f (Four.zero r) * S s ∧
    framed τ r a b d e o s t (Four.one r) = f (Four.one r) * S t :=
  (spin_frames τ r a b d e o s t).lift.exists.choose_spec

theorem framed_iff (hr : 0 < r) {A : Rep.{0} ℂ (Colored r w)} (c : cocycles₁ A) :
    TrivialAlong c (framed τ r a b d e o s t) ↔ TrivialAlong c f :=
  (spin_frames τ r a b d e o s t).trivial_iff c hr _
    (framed_endpoints τ r a b d e o s t).1 (framed_endpoints τ r a b d e o s t).2

theorem all_frames_iff (hr : 0 < r) {A : Rep.{0} ℂ (Colored r w)} (c : cocycles₁ A) :
    AllSlices τ r c ↔
      ∀ {m l j k : ℕ} (a : Fin m → K) (b : Fin l → K) (d : Fin j → K) (e : Fin k → K),
        0 < m → 0 < l → 0 < j → 0 < k →
        ∀ (o : Order w (τ ∘ joined a b d e)) (s t : Fin 4 → ℤ),
          TrivialAlong c (framed τ r a b d e o s t) := by
  constructor
  · intro h _ _ _ _ _ _ _ _ ha hb hd he o s t
    exact (framed_iff _ _ _ _ _ _ _ _ _ hr c).mpr (h _ _ _ _ ha hb hd he o)
  · intro h _ _ _ _ a b d e ha hb hd he o
    exact (framed_iff _ _ _ _ _ _ _ 0 0 hr c).mp (h a b d e ha hb hd he o 0 0)

end CatLib.Frobenius.Disk
