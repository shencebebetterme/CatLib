/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 11:54:50 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketRecut

/-! # Transport of packet intertwiners by chord words -/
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

variable {B}

theorem recut_action {V : Type} [AddCommGroup V] [Module ℂ V] {L : S → End ℂ V}
    (f : V →ₗ[ℂ] W) (hf : ∀ i v, f (L i v) = M i (f v)) (r : ℕ) (x y i : S) (v : V) :
    f (recut r L x y i v) = recut r M x y i (f v) := by
  have pow (j : S) (k : ℕ) (w : V) : f ((L j ^ k) w) = (M j ^ k) (f w) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ',pow_succ',End.mul_apply,End.mul_apply,hf,ih]
  unfold recut
  split_ifs <;> simp only [End.mul_apply,pow,hf]

variable (ok : S ⊆ Finset.Icc 1 n) (hr : 0 < r) (pq : Gap p q)
    (first : ∀ i : S, p ≤ i) {x y : S} (qx : q < x) (xy : x ≤ y)
include ok hr pq first qx xy

theorem recut_rep (B : Rep.{0} ℂ G) (i : S) :
    B.ρ (cutTwist n r p x y * D i * (cutTwist n r p x y)⁻¹) =
      recut r (fun j => B.ρ (D j)) x y i := by
  rw [twist_recut ok hr pq first qx xy]
  unfold recut
  split_ifs <;> simp only [map_mul,map_pow]

theorem recut_intertwines (f : intertwining B p q M) :
    f.val.comp (B.ρ (cutTwist n r p x y)) ∈ intertwining B p q (recut r M x y) := by
  intro i v
  let g := cutTwist n r p x y
  change f.val (B.ρ g (B.ρ (D i) v)) = recut r M x y i (f.val (B.ρ g v))
  rw [← recut_action (L := fun j => B.ρ (D j)) f.val f.property,
    ← recut_rep ok hr pq first qx xy B]
  rw [← End.mul_apply,← map_mul,← End.mul_apply,← map_mul]
  congr 3
  exact (inv_mul_cancel_right (g * D i) g).symm

variable [FiniteDimensional ℂ W]

theorem recut_multiplicity (B : Rep.{0} ℂ G) [FiniteDimensional ℂ B] (M : S → End ℂ W) :
    finrank ℂ (intertwining B p q M) ≤ finrank ℂ (intertwining B p q (recut r M x y)) := by
  let g := cutTwist n r p x y
  let F : intertwining B p q M →ₗ[ℂ] intertwining B p q (recut r M x y) := {
    toFun f := ⟨_,recut_intertwines ok hr pq first qx xy f⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  refine LinearMap.finrank_le_finrank_of_injective (show Function.Injective F from ?_)
  intro f k e
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  have h : f.val (B.ρ g (B.ρ g⁻¹ v)) = k.val (B.ρ g (B.ρ g⁻¹ v)) :=
    DFunLike.congr_fun (congrArg Subtype.val e) (B.ρ g⁻¹ v)
  rwa [B.ρ.self_inv_apply] at h

end CatLib.Frobenius.External.Chord.PacketTest
