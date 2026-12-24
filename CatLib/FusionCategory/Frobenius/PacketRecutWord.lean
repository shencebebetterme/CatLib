/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 11:56:35 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketRecutAction

/-! # Simultaneous changes of packet coordinates along a word of twists -/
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

def recuts (r : ℕ) (M : S → End ℂ W) : List (S × S) → S → End ℂ W
  | [] => M
  | (x,y)::L => recuts r (recut r M x y) L

def twistProduct (n r : ℕ) (p : S) : List (S × S) → orderedMoving (n := n) r 1 S
  | [] => 1
  | (x,y)::L => cutTwist n r p x y * twistProduct n r p L

def validCuts (q : S) (L : List (S × S)) : Prop :=
  ∀ a ∈ L, q < a.1 ∧ a.1 ≤ a.2

variable {B} (ok : S ⊆ Finset.Icc 1 n) (hr : 0 < r)
    (pq : Gap p q) (first : ∀ j : S, p ≤ j) {L : List (S × S)}
include ok hr pq first

theorem word_intertwines (valid : validCuts q L) (f : intertwining B p q M) :
    f.val.comp (B.ρ (twistProduct n r p L)) ∈ intertwining B p q (recuts r M L) := by
  induction L generalizing M with
  | nil => rw [twistProduct,map_one,recuts]; exact f.property
  | cons a L ih =>
    obtain ⟨x,y⟩ := a
    obtain ⟨qx,xy⟩ := valid (x,y) (by simp)
    have h := ih (fun a ha => valid a (List.mem_cons_of_mem _ ha))
      ⟨_,recut_intertwines ok hr pq first qx xy f⟩
    rw [twistProduct,map_mul,recuts]
    exact h

def wordTransport (ok : S ⊆ Finset.Icc 1 n) (hr : 0 < r) (pq : Gap p q)
    (first : ∀ j : S, p ≤ j) (valid : validCuts q L) (B : Rep.{0} ℂ G) (M : S → End ℂ W) :
    intertwining B p q M →ₗ[ℂ] intertwining B p q (recuts r M L) where
  toFun f := ⟨_,word_intertwines ok hr pq first valid f⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem word_injective (valid : validCuts q L) :
    Function.Injective (wordTransport ok hr pq first valid B M) := by
  intro f k e
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  let g := twistProduct n r p L
  have h : f.val (B.ρ g (B.ρ g⁻¹ v)) = k.val (B.ρ g (B.ρ g⁻¹ v)) :=
    DFunLike.congr_fun (congrArg Subtype.val e) (B.ρ g⁻¹ v)
  rwa [B.ρ.self_inv_apply] at h

theorem word_multiplicity [FiniteDimensional ℂ B] [FiniteDimensional ℂ W]
    (valid : validCuts q L) (M : S → End ℂ W) :
    finrank ℂ (intertwining B p q M) ≤ finrank ℂ (intertwining B p q (recuts r M L)) :=
  LinearMap.finrank_le_finrank_of_injective (word_injective ok hr pq first valid)

end CatLib.Frobenius.External.Chord.PacketTest
