/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 10:55:30 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiskCancel
public import CatLib.FusionCategory.Frobenius.DiskCut
public import CatLib.FusionCategory.Frobenius.DiskTable

/-! # The positive-content pentagon implies the full bar relation -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits IndTensor Semisimple
open BraidCoinvariants BraidCoinvariants.IndAlgebra ColoredBraid
open scoped IndTensor Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]
local notation "J" => Ind.yoneda (C := C)

open Dilation
variable {I : Type} [Fintype I] (F : I → C) [HasBiproduct F]
local notation "T" => total (⨁ F)
local notation "P" => IndTensor.pair


variable (p : PivotalStructure C) (c : I → ℕ) (u : FieldFour F)

/-- Only nonempty slots in a single fixed multidegree. -/
def PositivePentagon : Prop :=
  ∀ a b d e s : Index I, 0 < a.1 → 0 < b.1 → 0 < d.1 → 0 < e.1 → 0 < s.1 →
    c = a.2.val + b.2.val + d.2.val + e.2.val + s.2.val →
    ∀ v : 𝟙_ C ⟶ objectFive F a b d e s,
    u (merge a b) d e s (v ≫ edge0 F a b d e s) -
    u a (merge b d) e s (v ≫ edge1 F a b d e s) +
    u a b (merge d e) s (v ≫ edge2 F a b d e s) -
    u a b d (merge e s) (v ≫ edge3 F a b d e s) +
    u (merge s a) b d e (edge4 F p a b d e s v) = 0

def Supported : Prop :=
  ∀ a b d e, ¬ Active c a b d e → u a b d e = 0

theorem pentagon_of_positive (supp : Supported F c u) (cyc : Cyclic F p u)
    (hp : PositivePentagon F p c u) : Pentagon F p u := by
  obtain ⟨ξ,hξ,_⟩ := assembleFour F u
  intro a b d e s v
  by_cases ha : a.1 = 0
  · obtain ⟨w,h₀,h₄⟩ := cut F a b d e s p v ha
    rw [supp a (merge b d) e s (by simp [Active,ha]),
      supp a b (merge d e) s (by simp [Active,ha]),
      supp a b d (merge e s) (by simp [Active,ha]),
      ← hξ (merge a b) d e s,← hξ (merge s a) b d e,h₀,h₄,hξ,hξ]
    simpa only [LinearMap.zero_apply,sub_zero,add_zero] using cyc b d e s w
  by_cases hb : b.1 = 0
  · rw [supp a b (merge d e) s (by simp [Active,hb]),
      supp a b d (merge e s) (by simp [Active,hb]),
      supp (merge s a) b d e (by simp [Active,hb]),
      ← hξ (merge a b) d e s,← hξ a (merge b d) e s,cancel0 F a b d e s v hb]
    simp only [LinearMap.zero_apply]; abel
  by_cases hd : d.1 = 0
  · rw [supp (merge a b) d e s (by simp [Active,hd]),
      supp a b d (merge e s) (by simp [Active,hd]),
      supp (merge s a) b d e (by simp [Active,hd]),
      ← hξ a (merge b d) e s,← hξ a b (merge d e) s,cancel1 F a b d e s v hd]
    simp only [LinearMap.zero_apply]; abel
  by_cases he : e.1 = 0
  · rw [supp (merge a b) d e s (by simp [Active,he]),
      supp a (merge b d) e s (by simp [Active,he]),
      supp (merge s a) b d e (by simp [Active,he]),
      ← hξ a b (merge d e) s,← hξ a b d (merge e s),cancel2 F a b d e s v he]
    simp only [LinearMap.zero_apply]; abel
  by_cases hs : s.1 = 0
  · rw [supp (merge a b) d e s (by simp [Active,hs]),
      supp a (merge b d) e s (by simp [Active,hs]),
      supp a b (merge d e) s (by simp [Active,hs]),
      ← hξ a b d (merge e s),← hξ (merge s a) b d e,cancel3 F a b d e s v p hs]
    simp only [LinearMap.zero_apply]; abel
  by_cases hc : c = a.2.val + b.2.val + d.2.val + e.2.val + s.2.val
  · exact hp a b d e s (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb)
      (Nat.pos_of_ne_zero hd) (Nat.pos_of_ne_zero he) (Nat.pos_of_ne_zero hs) hc v
  rw [supp (merge a b) d e s (fun h => hc h.2.2.2.2),
    supp a (merge b d) e s (fun h => hc (h.2.2.2.2.trans (by unfold merge; dsimp only; ac_rfl))),
    supp a b (merge d e) s (fun h => hc (h.2.2.2.2.trans (by unfold merge; dsimp only; ac_rfl))),
    supp a b d (merge e s) (fun h => hc (h.2.2.2.2.trans (by unfold merge; dsimp only; ac_rfl))),
    supp (merge s a) b d e (fun h => hc (h.2.2.2.2.trans (by unfold merge; dsimp only; ac_rfl)))]
  simp

end CatLib.Frobenius.Disk
