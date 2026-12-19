/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:20:43 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketAction

/-! # The displacement across two translates of an omission subgroup -/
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

/-- The subgroup on all marks except the omitted one. -/
def away (n r : ℕ) (i : S) : Subgroup (orderedMoving (n := n) r 1 S) :=
  Subgroup.closure {g | ∃ a d : S, a ≠ i ∧ d ≠ i ∧ g = bothEnds n r a d}

/-- The subgroup fixing both the omitted primitive and its translate. -/
def seam (n r : ℕ) (p q i : S) : Subgroup (orderedMoving (n := n) r 1 S) :=
  away n r i ⊓ (away n r i).comap (MulAut.conj (packetStep n r p q i)⁻¹).toMonoidHom

local notation "O" => away (S := S) n r i
local notation "H" => seam (S := S) n r p q i

theorem away_twist {a d : S} (ai : a ≠ i) (di : d ≠ i) : T a d ∈ O :=
  Subgroup.subset_closure ⟨a,d,ai,di,rfl⟩

theorem away_motion (ip : i ≠ p) (iq : i ≠ q) {j : S} (ji : j ≠ i) : D j ∈ O :=
  (O).mul_mem (away_twist ji ip.symm) ((O).inv_mem (away_twist ji iq.symm))

theorem seam_iff (g : G) : g ∈ H ↔ g ∈ O ∧ (D i)⁻¹ * g * D i ∈ O := by
  change g ∈ O ∧ (D i)⁻¹ * g * ((D i)⁻¹)⁻¹ ∈ O ↔ _
  rw [inv_inv]

def seamFixed (p q i : S) : Submodule ℂ B :=
  ⨅ g : seam n r p q i, LinearMap.ker (B.ρ g.val - 1)

def omissionError (b : cocycles₁ B) (x : S → B) (p q i : S) : B :=
  transform b (packetStep n r p q i) (x i) - x i

variable {B} {b : cocycles₁ B} {x : S → B} (w : WindowWitness B b x)

theorem seamFixed_iff {v : B} :
    v ∈ seamFixed B p q i ↔ ∀ g ∈ H, B.ρ g v = v := by
  simp only [seamFixed,Submodule.mem_iInf,LinearMap.mem_ker,LinearMap.sub_apply,
    End.one_apply,sub_eq_zero,Subtype.forall]

include w
theorem away_fixes (g : G) (hg : g ∈ O) : transform b g (x i) = x i := by
  have sub : O ≤ fixesNegative b (x i) := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨a,d,ai,di,rfl⟩
    exact w.omitMark i a d ai di
  have eq : B.ρ g (x i) - x i = b g := sub hg
  change B.ρ g (x i) - b g = x i
  rw [← eq,sub_sub_cancel]

theorem omission_fixed : omissionError B b x p q i ∈ seamFixed B p q i := by
  rw [seamFixed_iff]
  intro g hg
  obtain ⟨a,d⟩ := (seam_iff g).mp hg
  have eq := away_fixes w _ d
  rw [map_mul,map_mul,map_inv,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply] at eq
  unfold omissionError
  rw [← difference,away_fixes w _ a]
  exact congrArg (fun v => v - x i) ((Equiv.symm_apply_eq _).mp eq)

end CatLib.Frobenius.External.Chord.PacketTest
