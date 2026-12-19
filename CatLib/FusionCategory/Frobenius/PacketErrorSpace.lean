/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:22:04 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketOmissionCrossing

/-! # Overlap constraints from all other omissions and all cuts containing a motion -/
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

def invariantsOn (K : Subgroup G) : Submodule ℂ B :=
  ⨅ g : K, LinearMap.ker (B.ρ g.val - 1)

theorem invariantsOn_iff {K : Subgroup G} {v : B} :
    v ∈ invariantsOn B K ↔ ∀ g ∈ K, B.ρ g v = v := by
  simp only [invariantsOn,Submodule.mem_iInf,LinearMap.mem_ker,LinearMap.sub_apply,
    End.one_apply,sub_eq_zero,Subtype.forall]

/-- All the equations are homogeneous. The same error must pass every test,
although the preimages may depend on the other omission or on the face. -/
def errorSpace (p q i : S) : Submodule ℂ B :=
  let δ := B.ρ (packetStep n r p q i) - 1
  seamFixed B p q i ⊓
    (⨅ j : S, ⨅ (_ : j ≠ i), ⨅ (_ : j ≠ p), ⨅ (_ : j ≠ q),
      (invariantsOn B (away n r i ⊓ away n r j)).map δ) ⊓
    ⨅ f : OrderedFace n S, ⨅ (_ : packetStep n r p q i ∈ f.cut r),
      (invariantsOn B (away n r i ⊓ f.cut r)).map δ

/-- Moving the primitive within the fixed space of the other packet motions
changes the error by a correctable vector. -/
def errorShift {W : Type} [AddCommGroup W] [Module ℂ W] (M : S → End ℂ W) (p q i : S) : Submodule ℂ W :=
  (⨅ j ∈ (active p q).erase i, LinearMap.ker (M j - 1)).map (M i - 1)

variable {B} {b : cocycles₁ B} {x : S → B} (w : WindowWitness B b x)
include w

theorem overlap_error {K : Subgroup G} (hi : D i ∈ K) {y : B} (hy : K ≤ fixesNegative b y) :
    omissionError B b x p q i ∈ (invariantsOn B (O ⊓ K)).map (B.ρ (D i) - 1) := by
  have fix (g : G) (hg : g ∈ K) : transform b g y = y := by
    have eq : B.ρ g y - y = b g := hy hg
    change B.ρ _ _ - b _ = _
    rw [← eq,sub_sub_cancel]
  refine ⟨x i - y,(invariantsOn_iff B).mpr ?_,?_⟩
  · intro g hg
    rw [← difference b,away_fixes w g hg.1,fix g hg.2]
  rw [LinearMap.sub_apply,End.one_apply,← difference b,fix _ hi,sub_sub_sub_cancel_right]
  rfl

theorem omission_mem : omissionError B b x p q i ∈ errorSpace B p q i := by
  simp only [errorSpace,Submodule.mem_inf,Submodule.mem_iInf]
  refine ⟨⟨omission_fixed w,?_⟩,?_⟩
  · intro j ji jp jq
    apply overlap_error w (away_motion jp jq ji.symm) (y := x j)
    intro g hg
    have h := away_fixes w g hg
    change B.ρ g (x j) - x j = b g
    calc
      _ = B.ρ g (x j) - (B.ρ g (x j) - b g) := congrArg (B.ρ g (x j) - ·) h.symm
      _ = _ := by abel
  intro f h
  obtain ⟨y,hy⟩ := w.localize f
  exact overlap_error w h (y := y) (fun g hg => hy ⟨g,hg⟩)


end CatLib.Frobenius.External.Chord.PacketTest
