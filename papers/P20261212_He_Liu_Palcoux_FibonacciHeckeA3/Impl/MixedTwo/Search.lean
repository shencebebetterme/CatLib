/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic

/-! # A short enumeration of the mixed rank-two dimension vectors

For a pair `(a,b)` the residue of `3a²−2ab+2b²` modulo 15 is a multiple
of three. Over the seven pairs its sum is at most 15, by the exceptional
ring projector. These constraints make the symmetric matrix search in
§7.1 unnecessary.
-/

@[expose] public section
namespace CatLib.MoritaClassification.MixedTwo
open Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

abbrev Point := ℕ × ℕ

def residue (p : Point) : ℕ :=
  (3 * p.1 ^ 2 + 2 * p.2 ^ 2 - 2 * p.1 * p.2) % 15

private def size (p : Point) := p.1 ^ 2 + p.2 ^ 2

private def points : List Point :=
  ((List.range 10).flatMap fun a => (List.range 15).map (a, ·)).filter
    fun p => p.1 + p.2 > 0 && residue p % 3 == 0

/-- Choose a pair of largest squared norm. The remaining Gram matrix
must be positive semidefinite at every stage. -/
private def search : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List (List Point)
  | 0, x, y, z, _, _ => if x + y + z == 0 then [[]] else []
  | n+1, x, y, z, budget, limit =>
    if y^2 > x*z then [] else
    points.flatMap fun p =>
      if size p ≤ limit && x + z ≤ (n+1) * size p &&
          p.1^2 ≤ x && p.1 * p.2 ≤ y && p.2^2 ≤ z && residue p ≤ budget then
        (search n (x-p.1^2) (y-p.1*p.2) (z-p.2^2) (budget-residue p) (size p)).map (p :: ·)
      else []

def regular : List Point := [(8,12),(3,6),(2,3),(2,3),(1,3),(1,3),(1,0)]
def odd : List Point := [(5,8),(4,7),(4,7),(3,6),(4,4),(1,1),(1,1)]

private theorem certificate : search 7 84 132 216 15 300 = [odd, regular] := by
  decide +kernel

variable {ι : Type*}

private theorem covers (p : ι → Point) (ok : ∀ i, p i ∈ points)
    (n x y z budget limit : ℕ) (s : Finset ι) (card : s.card = n)
    (hx : ∑ i ∈ s, (p i).1^2 = x) (hy : ∑ i ∈ s, (p i).1 * (p i).2 = y)
    (hz : ∑ i ∈ s, (p i).2^2 = z)
    (cost : ∑ i ∈ s, residue (p i) ≤ budget)
    (bound : ∀ i ∈ s, size (p i) ≤ limit) :
    ∃ L ∈ search n x y z budget limit, ∀ d, L.count d = ∑ i ∈ s, if p i = d then 1 else 0 := by
  classical
  induction n generalizing x y z budget limit s with
  | zero =>
    have hs := Finset.card_eq_zero.mp card
    subst s x y z
    exact ⟨[], by simp [search], by simp⟩
  | succ n ih =>
    obtain ⟨m, hm, large⟩ := s.exists_max_image (fun i => size (p i))
      (Finset.card_pos.mp (by omega))
    have gram : y^2 ≤ x*z := by
      rw [← hx, ← hy, ← hz]
      exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have mx : x + z ≤ (n+1) * size (p m) := by
      rw [← hx, ← hz, ← sum_add_distrib, ← card, ← Nat.nsmul_eq_mul, ← sum_const]
      exact sum_le_sum large
    have take (f : Point → ℕ) :
        (∑ i ∈ s.erase m, f (p i)) + f (p m) = ∑ i ∈ s, f (p i) :=
      sum_erase_add _ _ hm
    have ax := (take (fun v => v.1^2)).trans hx
    have ay := (take (fun v => v.1*v.2)).trans hy
    have az := (take (fun v => v.2^2)).trans hz
    have ac := (take residue).trans_le cost
    obtain ⟨L, mem, count⟩ := ih (x-(p m).1^2) (y-(p m).1*(p m).2)
      (z-(p m).2^2) (budget-residue (p m)) (size (p m)) (s.erase m)
      (by rw [card_erase_of_mem hm, card]; rfl) (by omega) (by omega) (by omega)
      (by omega) (fun i hi => large i (mem_of_mem_erase hi))
    refine ⟨p m :: L, ?_, ?_⟩
    · rw [search, ite_eq_right (not_lt.mpr gram)]
      refine List.mem_flatMap.mpr ⟨p m, ok m, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      rw [ite_eq_left (by have := bound m hm; omega)]
      exact List.mem_map.mpr ⟨L, mem, rfl⟩
    · intro d
      rw [List.count_cons, count]
      simpa only [beq_iff_eq] using take (fun v => if v = d then 1 else 0)

/-- Exactly two multisets can occur subject to the Gram and residue
conditions. Equality of counts is independent of the ordering of simples. -/
theorem profiles [Fintype ι] (p : ι → Point) (card : Fintype.card ι = 7)
    (pos : ∀ i, 0 < (p i).1 + (p i).2)
    (xx : ∑ i, (p i).1^2 = 84) (xy : ∑ i, (p i).1 * (p i).2 = 132)
    (yy : ∑ i, (p i).2^2 = 216)
    (div : ∀ i, residue (p i) % 3 = 0)
    (cost : ∑ i, residue (p i) ≤ 15) :
    ∃ L, (L = regular ∨ L = odd) ∧ ∀ d, L.count d = (univ.filter fun i => p i = d).card := by
  have x (i) : (p i).1^2 ≤ 84 := by
    rw [← xx]
    exact single_le_sum (f := fun i => (p i).1^2) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have y (i) : (p i).2^2 ≤ 216 := by
    rw [← yy]
    exact single_le_sum (f := fun i => (p i).2^2) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have ok (i) : p i ∈ points := by
    have a : (p i).1 < 10 := by nlinarith [x i]
    have b : (p i).2 < 15 := by nlinarith [y i]
    rw [points, List.mem_filter]
    refine ⟨List.mem_flatMap.mpr ⟨(p i).1, List.mem_range.mpr a,
      List.mem_map.mpr ⟨(p i).2, List.mem_range.mpr b, rfl⟩⟩, ?_⟩
    simp [pos i, div i]
  obtain ⟨L, mem, count⟩ := covers p ok 7 84 132 216 15 300 univ card xx xy yy cost
    (fun i _ => Nat.add_le_add (x i) (y i))
  rw [certificate] at mem
  exact ⟨L, by simpa [or_comm] using mem, fun d => by simpa using count d⟩

end CatLib.MoritaClassification.MixedTwo
