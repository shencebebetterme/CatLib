/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 06:49:43 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FacePrimitive

/-! # Three dimensions from each pair of consecutive marks -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {n r : ℕ} {S : Finset ℕ}
    {B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)} [FiniteDimensional ℂ B]
    {β : cocycles₁ B} {x : S → B}
local notation "T" => bothEnds (S := S) n r
local notation "F" => delta (homogeneous β)
local notation "v" => (fun i => (x i,(1 : ℂ)))

local notation "K" => markKernel β

namespace WindowWitness
variable (w : WindowWitness B β x)
include w

/-- Two successive kernel conditions eliminate the single-mark primitives
in turn. The primitive of the separating face survives both. -/
theorem pair_growth_in (size : 6 ≤ S.card) {l a b h : S} (la : CyclicGap l a)
    (ab : CyclicGap a b) (bh : CyclicGap b h)
    (L : Submodule ℂ (B × ℂ)) (single : ∀ i, i ≠ h → v i ∈ L)
    (fan : ∀ u, (∀ i, F h i u = 0) → u ∈ L) :
    3 ≤ finrank ℂ (K ({a,b} : Set S)ᶜ ⊓ L : Submodule ℂ (B × ℂ)) := by
  let U := K ({a,b} : Set S)ᶜ ⊓ L
  let W := U ⊓ LinearMap.ker (F l b)
  let V := W ⊓ LinearMap.ker (F a h)
  have ma : v a ∈ U := ⟨fun i j hi hj => w.support i j a (by grind) (by grind),
    single _ (CyclicGap.two w.size ab bh)⟩
  have mb : v b ∈ U := ⟨fun i j hi hj => w.support i j b (by grind) (by grind),single _ bh.ne⟩
  have mw : v a ∈ W := ⟨ma,w.support _ _ _ la.ne.symm ab.ne⟩
  have t : W < U := lt_iff_le_not_ge.mpr
    ⟨inf_le_left,fun le => (w.hit_next size la ab).2 (le mb).2⟩
  have s : V < W := lt_iff_le_not_ge.mpr
    ⟨inf_le_left,fun le => (w.hit_next size ab bh).1 (le mw).2⟩
  obtain ⟨z,hz,one,two⟩ := w.adjacent_primitive la ab bh
  have mem : (z,(1 : ℂ)) ∈ L := by
    apply fan
    intro i
    rw [w.rules.symm h i]
    by_cases e : i = a
    · rwa [e]
    by_cases f : i = b
    · rw [f,w.side_next size bh,LinearMap.zero_apply]
    have := CyclicGap.two w.size ab bh
    have := bh.ne
    exact hz i h (by grind) (by grind)
  have p : ⊥ < V := by
    have m : (z,(1 : ℂ)) ∈ V := ⟨⟨⟨hz,mem⟩,one⟩,two⟩
    exact bot_lt_iff_ne_bot.mpr fun eq => by simp [eq] at m
  have a₁ := Submodule.finrank_lt_finrank_of_lt t
  have a₂ := Submodule.finrank_lt_finrank_of_lt s
  have a₃ := Submodule.finrank_lt_finrank_of_lt p
  change 3 ≤ finrank ℂ U
  omega

theorem pair_growth (size : 6 ≤ S.card) {l a b h : S} (la : CyclicGap l a)
    (ab : CyclicGap a b) (bh : CyclicGap b h) :
    3 ≤ finrank ℂ (K ({a,b} : Set S)ᶜ) := by
  have h := w.pair_growth_in size la ab bh ⊤ (fun _ _ => trivial) (fun _ _ => trivial)
  rwa [inf_top_eq] at h

theorem pair_step (size : 6 ≤ S.card) {P Q : Set S} (sub : Q ⊆ P)
    {p q l a b h : S} (g : Gap p q) (hp : p ∈ Q) (hq : q ∈ Q)
    (la : CyclicGap l a) (ab : CyclicGap a b) (bh : CyclicGap b h)
    (ha : a ∈ P) (hb : b ∈ P) (za : a ∉ Q) (zb : b ∉ Q) :
    finrank ℂ (K P) + 3 ≤ finrank ℂ (K Q) :=
  (Nat.add_le_add_left (w.pair_growth size la ab bh) _).trans
    (w.kernel_sum (P := P) (Q := ({a,b} : Set S)ᶜ) (R := Q) (by grind) (by grind) g hp hq)

end WindowWitness
end CatLib.Frobenius.External.Chord
