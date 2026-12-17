/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 06:48:07 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkKernel

/-! # A common primitive on both sides of a diagonal -/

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

local notation "K" => markKernel β


private theorem inner_mem {a b i : S} :
    i.val ∈ inner S a.val b.val ↔ a ≤ i ∧ i ≤ b :=
  (Finset.mem_filter).trans (and_iff_right i.property)

private theorem outer_mem {a b i : S} :
    i.val ∈ outer S a.val b.val ↔ i ≤ a ∨ b ≤ i :=
  (Finset.mem_filter).trans (and_iff_right i.property)

private theorem on_branch {U : Finset ℕ} {i j : S} (hi : i.val ∈ U) (hj : j.val ∈ U) :
    (T i j).val ∈ orderedMoving r 1 U := by
  have one (p q : S) (hp : p.val ∈ U) (hq : q.val ∈ U) (lt : p < q) :
      (T p q).val ∈ orderedMoving r 1 U := by
    rw [both_lt lt,edge_val n r lt]
    exact Subgroup.subset_closure ⟨_,hp,_,hq,lt,rfl⟩
  rcases lt_trichotomy i j with h|h|h
  · exact one i j hi hj h
  · rw [h,both_self]; exact Subgroup.one_mem _
  rw [both_swap]; exact one j i hj hi h

namespace WindowWitness
variable (w : WindowWitness B β x)
include w

omit [FiniteDimensional ℂ B] in
theorem face_primitive {a b : S} (ab : a < b)
    (inside : ∃ i, a < i ∧ i < b) (outside : ∃ i, i < a ∨ b < i) :
    ∃ z : B, ∀ i j : S, ((a ≤ i ∧ i ≤ b) ∧ (a ≤ j ∧ j ≤ b)) ∨
      ((i ≤ a ∨ b ≤ i) ∧ (j ≤ a ∨ b ≤ j)) → F i j (z,1) = 0 := by
  have proper : Proper S a.val b.val := by
    refine ⟨a.property,b.property,ab,Finset.card_lt_card ⟨Finset.filter_subset _ _,?_⟩,
      Finset.card_lt_card ⟨Finset.filter_subset _ _,?_⟩⟩
    · obtain ⟨i,hi⟩ := outside
      intro le
      have := inner_mem.mp (le i.property)
      grind
    obtain ⟨i,hi⟩ := inside
    intro le
    have := outer_mem.mp (le i.property)
    grind
  let f : OrderedFace n S := ⟨1,S,a.val,b.val,w.ok,rfl,proper⟩
  obtain ⟨z,hz⟩ := w.localize f
  refine ⟨z,fun i j h => (zero_iff β _ _).mpr (hz ⟨T i j,?_⟩)⟩
  change (T i j).val ∈ orderedMoving r 1 (inner S a.val b.val) ⊔
    orderedMoving r 1 (outer S a.val b.val)
  rcases h with ⟨u,t⟩|⟨u,t⟩
  · exact (le_sup_left : orderedMoving (n := n) r 1 (inner S a.val b.val) ≤ _)
      (on_branch (inner_mem.mpr u) (inner_mem.mpr t))
  exact (le_sup_right : orderedMoving (n := n) r 1 (outer S a.val b.val) ≤ _)
    (on_branch (outer_mem.mpr u) (outer_mem.mpr t))

omit [FiniteDimensional ℂ B] in
theorem adjacent_primitive {l a b h : S} (la : CyclicGap l a)
    (ab : CyclicGap a b) (bh : CyclicGap b h) :
    ∃ z : B, (z,(1 : ℂ)) ∈ K ({a,b} : Set S)ᶜ ∧ F l b (z,1) = 0 ∧ F a h (z,1) = 0 := by
  have lb := CyclicGap.two w.size la ab
  have ah := CyclicGap.two w.size ab bh
  have lh := CyclicGap.three w.size la ab bh
  have shape (i : S) (hi : i ≠ a) (hj : i ≠ b) :
      (l < a ∧ a < b ∧ b < h ∧ (i ≤ l ∨ h ≤ i)) ∨
      (h < l ∧ h ≤ i ∧ i ≤ l ∧ (a < h ∨ l < a) ∧ (b < h ∨ l < b)) := by
    have la₁ := la.ne
    have ab₁ := ab.ne
    have bh₁ := bh.ne
    have facts (j k : S) (g : CyclicGap j k) :
        (j < k ∧ (i ≤ j ∨ k ≤ i)) ∨
        (k < j ∧ (k ≤ i ∧ i ≤ j) ∧ (k ≤ l ∧ l ≤ j) ∧ (k ≤ h ∧ h ≤ j) ∧
          (k ≤ a ∧ a ≤ j) ∧ (k ≤ b ∧ b ≤ j)) :=
      g.imp (fun f => ⟨f.lt,f.out i⟩) (fun f => ⟨f.1,f.2 i,f.2 l,f.2 h,f.2 a,f.2 b⟩)
    have := facts l a la
    have := facts a b ab
    have := facts b h bh
    grind (splits := 20)
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({l,a,b,h} : Finset S).card < Finset.univ.card by
      rw [Finset.card_univ,Fintype.card_coe]
      have := Finset.card_insert_le l ({a,b,h} : Finset S)
      have : ({a,b,h} : Finset S).card ≤ 3 := Finset.card_le_three
      have := w.size
      omega)
  simp at hi
  rcases shape i (by grind) (by grind) with u|u
  · obtain ⟨z,fix⟩ := w.face_primitive (show l < h by grind) ⟨a,by grind⟩ ⟨i,by grind⟩
    refine ⟨z,?_,fix _ _ (.inl (by grind)),fix _ _ (.inl (by grind))⟩
    intro j k hj hk
    have := shape j (by grind) (by grind)
    have := shape k (by grind) (by grind)
    exact fix _ _ (.inr (by grind))
  obtain ⟨z,fix⟩ := w.face_primitive (show h < l by grind) ⟨i,by grind⟩ ⟨a,by grind⟩
  refine ⟨z,?_,fix _ _ (.inr (by grind)),fix _ _ (.inr (by grind))⟩
  intro j k hj hk
  have := shape j (by grind) (by grind)
  have := shape k (by grind) (by grind)
  exact fix _ _ (.inl (by grind))

end WindowWitness
end CatLib.Frobenius.External.Chord
