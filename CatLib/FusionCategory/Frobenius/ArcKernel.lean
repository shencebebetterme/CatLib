/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 07:10:44 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ArcIndex
public import CatLib.FusionCategory.Frobenius.IntervalGrowth
public import CatLib.FusionCategory.Frobenius.PairGrowth

/-! # Fixed spaces on cyclic intervals of marks -/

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

open ArcIndex

theorem extension_index {a y m j : S} (ok : S ⊆ Finset.Icc 1 n) (size : 6 ≤ S.card)
    (ym : CyclicGap y m) (mj : CyclicGap m j)
    (h : 2 < idx a y) (u : idx a y < idx a m) (t : idx a m < idx a j) :
    Extension n r y j a m (point a 1) (point a 2) := by
  apply extension_cycle ok (step a (k := 1) (by omega) (by omega)) ym mj
  intro k hk
  have c : 0 < idx a k ∧ idx a k < idx a y := by
    rcases hk with rfl|rfl <;> rw [at_point a (by omega)] <;> omega
  have := ordered c.1 c.2
  have := ordered c.1 (c.2.trans u)
  have := ordered c.1 (c.2.trans (u.trans t))
  have := ordered (c.1.trans c.2) u
  have := ordered (c.1.trans c.2) (u.trans t)
  have := ordered (c.1.trans (c.2.trans u)) t
  grind

namespace WindowWitness
variable (w : WindowWitness B β x)
include w

omit [FiniteDimensional ℂ B] in
theorem arc_primitive {a l : S} (in₁ : 2 ≤ idx a l) (out : idx a l + 2 ≤ S.card) :
    ∃ z : B, ∀ i j : S, (idx a i ≤ idx a l ∧ idx a j ≤ idx a l) ∨
      ((i = a ∨ idx a l ≤ idx a i) ∧ (j = a ∨ idx a l ≤ idx a j)) → F i j (z,1) = 0 := by
  have ne : a ≠ l := by rintro rfl; simp at in₁
  have interior (i j : S) (h : 2 ≤ idx i j) :
      ∃ k, k ≠ i ∧ k ≠ j ∧ idx i k ≤ idx i j := by
    have := bound i j
    have p := at_point i (k := 1) (by omega)
    exact ⟨point i 1,by grind [start],by grind,by omega⟩
  have := ArcIndex.complement a l ne
  obtain ⟨p,pa,pl,hp⟩ := interior a l in₁
  obtain ⟨q,ql,qa,hq⟩ := interior l a (by omega)
  rcases ne.lt_or_gt with h|h
  · rw [ArcIndex.mem _ _ _ h] at hp
    rw [wrap _ _ _ h] at hq
    obtain ⟨z,fix⟩ := w.face_primitive h ⟨p,by grind⟩ ⟨q,by grind⟩
    refine ⟨z,fun i j e => fix i j ?_⟩
    rw [← other _ _ _ ne,← other _ _ _ ne,ArcIndex.mem _ _ _ h,ArcIndex.mem _ _ _ h,
      wrap _ _ _ h,wrap _ _ _ h] at e
    exact e
  rw [wrap _ _ _ h] at hp
  rw [ArcIndex.mem _ _ _ h] at hq
  obtain ⟨z,fix⟩ := w.face_primitive h ⟨q,by grind⟩ ⟨p,by grind⟩
  refine ⟨z,fun i j e => fix i j ?_⟩
  rw [← other _ _ _ ne,← other _ _ _ ne,wrap _ _ _ h,wrap _ _ _ h,
    ArcIndex.mem _ _ _ h,ArcIndex.mem _ _ _ h] at e
  exact e.symm

theorem arc_step_in (size : 6 ≤ S.card) (a : S) {k : ℕ} (lo : 2 ≤ k) (hi : k+4 ≤ S.card)
    (L : Submodule ℂ (B × ℂ)) (single : ∀ i, i ≠ a → v i ∈ L)
    (fan : ∀ u, (∀ i, F a i u = 0) → u ∈ L) :
    finrank ℂ ↥(K (segment a (k+1)) ⊓ L) + 2 ≤ finrank ℂ ↥(K (segment a k) ⊓ L) := by
  let l := point a k
  let y := point a (k+1)
  let m := point a (k+2)
  let j := point a (k+3)
  have hl : idx a l = k := at_point a (by omega)
  have hy : idx a y = k+1 := at_point a (by omega)
  have hm : idx a m = k+2 := at_point a (by omega)
  have hj : idx a j = k+3 := at_point a (by omega)
  have ym : CyclicGap y m := step a (k := k+1) (by omega) (by omega)
  have mj : CyclicGap m j := step a (k := k+2) (by omega) (by omega)
  obtain ⟨z,hz⟩ := w.arc_primitive (a := a) (l := l) (by omega) (by omega)
  rw [hl] at hz
  have no : (z,(1 : ℂ)) ∉ K (segment a (k+1)) := by
    intro h
    have zero : (z,(1 : ℂ)) = 0 := by
      apply w.packet_zero_next (step a (k := k) (by omega) (by omega))
      rintro i t (rfl|rfl)
      · by_cases e : idx a i ≤ k
        · exact hz _ _ (.inl ⟨e,hl.le⟩)
        exact hz _ _ (.inr ⟨.inr (by omega),.inr hl.ge⟩)
      by_cases e : idx a i ≤ k
      · exact h i y (Nat.le_succ_of_le e) hy.le
      exact hz i y (.inr ⟨.inr (by omega),.inr (by omega)⟩)
    simp at zero
  have e := extension_index (n := n) (r := r) (a := a) w.ok size ym mj (by omega) (by omega) (by omega)
  refine w.grow_in (fun _ h => Nat.le_succ_of_le h) e
    (show ¬ idx a y ≤ k by omega) hy.le (by show idx a a ≤ k+1; simp)
    (by show idx a (point a 1) ≤ k+1; rw [at_point _ (by omega)]; omega)
    (by show idx a (point a 2) ≤ k+1; rw [at_point _ (by omega)]; omega)
    (w.hit_next size ym mj).1 (fun i t hi ht => hz i t (.inl ⟨hi,ht⟩)) no ?_ ?_ L ?_ ?_
  · exact hz y j (.inr ⟨.inr (by omega),.inr (by omega)⟩)
  · exact hz y a (.inr ⟨.inr (by omega),.inl rfl⟩)
  · apply fan
    intro i
    apply hz a i
    rw [start]
    grind
  exact single y (by intro h; rw [h,start] at hy; omega)

theorem arc_step (size : 6 ≤ S.card) (a : S) {k : ℕ} (lo : 2 ≤ k) (hi : k+4 ≤ S.card) :
    finrank ℂ (K (segment a (k+1))) + 2 ≤ finrank ℂ (K (segment a k)) := by
  have h := w.arc_step_in size a lo hi ⊤ (fun _ _ => trivial) (fun _ _ => trivial)
  rwa [inf_top_eq,inf_top_eq] at h

/-- A cyclic interval with k edges omits s-k-1 marks. Each omission
after the first contributes at least two dimensions. -/
theorem arc_count_in (size : 6 ≤ S.card) (a : S) {k : ℕ} (lo : 2 ≤ k) (hi : k+3 ≤ S.card)
    (L : Submodule ℂ (B × ℂ)) (single : ∀ i, i ≠ a → v i ∈ L)
    (fan : ∀ u, (∀ i, F a i u = 0) → u ∈ L) :
    2 * S.card ≤ finrank ℂ ↥(K (segment a k) ⊓ L) + 2*k + 3 := by
  induction rest : S.card - (k+3) generalizing k with
  | succ m ih =>
    have := ih (k := k+1) (by omega) (by omega) (by omega)
    have := w.arc_step_in size a lo (by omega) L single fan
    omega
  | zero =>
    have bh := step a (k := k+2) (by omega) (by omega)
    rw [show k+2+1 = S.card by omega,full] at bh
    have h := w.pair_growth_in size (step a (k := k) (by omega) (by omega))
      (step a (k := k+1) (by omega) (by omega)) bh L single fan
    have sub : segment a k ⊆ ({point a (k+1),point a (k+2)} : Set S)ᶜ := by
      intro i hi
      change idx a i ≤ k at hi
      simp only [Set.mem_compl_iff,Set.mem_insert_iff,Set.mem_singleton_iff]
      rintro (rfl|rfl) <;> rw [at_point a (by omega)] at hi <;> omega
    have t : 3 ≤ finrank ℂ ↥(K (segment a k) ⊓ L) :=
      h.trans (Submodule.finrank_mono (fun _ m => ⟨fun i j u z => m.1 i j (sub u) (sub z),m.2⟩))
    omega

theorem arc_count (size : 6 ≤ S.card) (a : S) {k : ℕ} (lo : 2 ≤ k) (hi : k+3 ≤ S.card) :
    2 * S.card ≤ finrank ℂ (K (segment a k)) + 2*k + 3 := by
  have h := w.arc_count_in size a lo hi ⊤ (fun _ _ => trivial) (fun _ _ => trivial)
  rwa [inf_top_eq] at h

theorem arc_bound (size : 6 ≤ S.card) (a : S) {k : ℕ} (lo : 2 ≤ k) (hi : k+2 ≤ S.card) :
    2 * S.card ≤ finrank ℂ (K (segment a k)) + 2*k + 3 := by
  rcases hi.eq_or_lt with e|big
  · let i := point a (k+1)
    have out : i ∉ segment a k := by
      change ¬ idx a (point a (k+1)) ≤ k
      rw [at_point a (by omega)]
      omega
    have mem : v i ∈ K (segment a k) :=
      fun j l hj hl => w.support j l i (by grind) (by grind)
    have ne : ⊥ < K (segment a k) :=
      bot_lt_iff_ne_bot.mpr fun t => by simp [t] at mem
    have := Submodule.finrank_lt_finrank_of_lt ne
    omega
  exact w.arc_count size a lo big

end WindowWitness
end CatLib.Frobenius.External.Chord
