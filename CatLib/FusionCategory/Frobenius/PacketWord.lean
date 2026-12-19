/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:37:41 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketParameterGluing

/-! # Signed chord words with the incident primitive at the origin -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {n r : ℕ} {S : Finset ℕ}
    {i : S} (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "T" => bothEnds (S := S) n r
open Defect
local notation "G" => orderedMoving (n := n) r 1 S
local notation "O" => away (S := S) n r i
local notation "F" => incident (S := S) n r i

abbrev ChordWord (S : Finset ℕ) := List (↥S × ↥S × Bool)

def letter (n r : ℕ) (a : ↥S × ↥S × Bool) : orderedMoving (n := n) r 1 S :=
  if a.2.2 then bothEnds n r a.1 a.2.1 else (bothEnds n r a.1 a.2.1)⁻¹

def endpoint (n r : ℕ) (w : ChordWord S) : orderedMoving (n := n) r 1 S :=
  (w.map (letter n r)).prod

theorem endpoint_append (u w : ChordWord S) :
    endpoint n r (u ++ w) = endpoint n r u * endpoint n r w := by
  simp [endpoint]

theorem endpoint_cons (a : ↥S × ↥S × Bool) (w : ChordWord S) :
    endpoint n r (a :: w) = letter n r a * endpoint n r w := by
  simp [endpoint]

/-- Read every group element, using both orientations of a chord twist. -/
theorem read_word (g : G) : ∃ w : ChordWord S, endpoint n r w = g := by
  let K : Subgroup G := {
    carrier := {u | (∃ w : ChordWord S, endpoint n r w = u) ∧
      (∃ w : ChordWord S, endpoint n r w = u⁻¹)}
    one_mem' := ⟨⟨[],rfl⟩,⟨[],by rw [inv_one]; rfl⟩⟩
    mul_mem' := by
      rintro a d ⟨⟨u,hu⟩,⟨v,hv⟩⟩ ⟨⟨w,hw⟩,⟨z,hz⟩⟩
      exact ⟨⟨u++w,by rw [endpoint_append,hu,hw]⟩,
        ⟨z++v,by rw [endpoint_append,hz,hv,mul_inv_rev]⟩⟩
    inv_mem' := by
      rintro a ⟨h,k⟩
      exact ⟨k,by rw [inv_inv]; exact h⟩ }
  have all : ⊤ ≤ K := by
    apply generated
    intro a d ad
    rw [← both_lt ad]
    exact ⟨⟨[(a,d,true)],by simp [endpoint,letter]⟩,
      ⟨[(a,d,false)],by simp [endpoint,letter]⟩⟩
  exact (all (Subgroup.mem_top g)).1

/-- Zero on the incident letters, the ordinary coboundary on the others. -/
def offset (i : S) (a : ↥S × ↥S × Bool) : End ℂ B :=
  if a.1 = i ∨ a.2.1 = i then 0 else B.ρ (letter n r a) - 1

def periodMap (i : S) : ChordWord S → End ℂ B
  | [] => 0
  | a :: w => B.ρ (letter n r a) * periodMap i w + offset B i a

theorem period_append (u w : ChordWord S) (v : B) :
    periodMap B i (u ++ w) v =
      B.ρ (endpoint n r u) (periodMap B i w v) + periodMap B i u v := by
  induction u with
  | nil => simp [endpoint,periodMap]
  | cons a u ih =>
    rw [List.cons_append,periodMap,periodMap,endpoint_cons,map_mul,
      LinearMap.add_apply,End.mul_apply,ih,map_add,LinearMap.add_apply,End.mul_apply,
      End.mul_apply,add_assoc]


end CatLib.Frobenius.External.Chord.PacketTest
