/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 06:31:59 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketChain
public import CatLib.FusionCategory.Frobenius.WindowWitness

/-! # Short diagonals across the end of the linear order -/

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


theorem CyclicGap.no_triangle {a b c : S} (size : 5 ≤ S.card)
    (ab : CyclicGap a b) (bc : CyclicGap b c) (ca : CyclicGap c a) : False := by
  obtain ⟨k,_,h⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({a,b,c} : Finset S).card < Finset.univ.card by
      rw [Finset.card_univ,Fintype.card_coe]; exact lt_of_le_of_lt Finset.card_le_three (by omega))
  have cuts (i j : S) (g : CyclicGap i j) :
      (i < j ∧ (k ≤ i ∨ j ≤ k)) ∨ (j < i ∧ j ≤ k ∧ k ≤ i) :=
    g.imp (fun t => ⟨t.lt,t.out k⟩) (fun t => ⟨t.1,t.2 k⟩)
  have := cuts a b ab
  have := cuts b c bc
  have := cuts c a ca
  have wrap (i j t : S) (g : CyclicGap i j) (h : j < i) : j ≤ t ∧ t ≤ i :=
    g.elim (fun e => (not_lt.mpr h.le e.lt).elim) (fun e => e.2 t)
  have := wrap a b c ab
  have := wrap b c a bc
  have := wrap c a b ca
  simp at h
  grind

theorem CyclicGap.two {a b c : S} (size : 5 ≤ S.card)
    (ab : CyclicGap a b) (bc : CyclicGap b c) : a ≠ c := by
  rintro rfl
  obtain ⟨k,_,h⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({a,b} : Finset S).card < Finset.univ.card by
      rw [Finset.card_univ,Fintype.card_coe]; exact lt_of_le_of_lt Finset.card_le_two (by omega))
  simp at h
  have cuts (i j : S) (g : CyclicGap i j) :
      (i < j ∧ (k ≤ i ∨ j ≤ k)) ∨ (j < i ∧ j ≤ k ∧ k ≤ i) :=
    g.imp (fun t => ⟨t.lt,t.out k⟩) (fun t => ⟨t.1,t.2 k⟩)
  have := cuts a b ab
  have := cuts b a bc
  grind

theorem CyclicGap.three {a b c d : S} (size : 5 ≤ S.card)
    (ab : CyclicGap a b) (bc : CyclicGap b c) (cd : CyclicGap c d) : a ≠ d :=
  fun e => CyclicGap.no_triangle size ab bc (e.symm ▸ cd)

theorem CyclicGap.sep {i m j k l : S} (a : CyclicGap i m) (b : CyclicGap m j)
    (hk : k ≠ m) (hl : l ≠ m) : Separated k l i j := by
  have cuts (x y : S) (g : CyclicGap x y) :
      (x < y ∧ (k ≤ x ∨ y ≤ k) ∧ (l ≤ x ∨ y ≤ l)) ∨
      (y < x ∧ y ≤ k ∧ k ≤ x ∧ y ≤ l ∧ l ≤ x) :=
    g.imp (fun t => ⟨t.lt,t.out k,t.out l⟩)
      (fun t => ⟨t.1,(t.2 k).1,(t.2 k).2,t.2 l⟩)
  have := cuts i m a
  have := cuts m j b
  unfold Separated
  grind (splits := 18)

namespace WindowWitness
variable (w : WindowWitness B β x)
include w

theorem side_next (size : 6 ≤ S.card) {i j : S} (a : CyclicGap i j) : F i j = 0 := by
  rcases a with g|⟨_,h⟩
  · exact w.edge_zero g
  obtain ⟨p,q,_,_,_,_,g,_⟩ := six_marks size
  have detect : DetectsPackets (send β) :=
    detects_packets B w.level w.ok w.size w.irr β w.localize w.fail
  have t : send β (T i j) = 1 := by
    apply detect g
    intro k
    have comm (l : S) : Commute (T i j) (T k l) := by
      apply commute_of_separated w.ok
      have := h k
      have := h l
      unfold Separated; grind
    exact ((comm p).mul_right (comm q).inv_right).map _
  have eq : homogeneous β (T i j) = homogeneous β 1 :=
    (same β).mpr (t.trans (map_one _).symm)
  simp only [delta,eq,map_one,sub_self]

theorem hit_next (size : 6 ≤ S.card) {i m j : S} (a : CyclicGap i m) (b : CyclicGap m j) :
    F i j (v i) ≠ 0 ∧ F i j (v j) ≠ 0 := by
  have ne := CyclicGap.two w.size a b
  constructor
  · obtain ⟨k,rfl|rfl,h⟩ := w.reaches_next i b a.ne.symm ne.symm
    · simp [w.side_next size a] at h
    exact h
  rw [w.rules.symm]
  obtain ⟨k,rfl|rfl,h⟩ := w.reaches_next j a ne b.ne
  · exact h
  rw [w.rules.symm j k,w.side_next size b,LinearMap.zero_apply] at h
  contradiction

end WindowWitness
end CatLib.Frobenius.External.Chord
