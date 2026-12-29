/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:21:33 +08:00
-/
module

public import CatLib.Models.SlTwo.TadpoleEdges

/-! # Edge ratios along the tadpole

Starting at the tensor unit the path visits `0, r, 1, r-1, …`.
The final step is a loop. The row sum of the ratios of opposite
edge weights determines the forward ratio at every vertex.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.Tadpole
open Finset
variable {r : ℕ}
local notation "J" => Fin (r+1)

/-- Walk from the tensor unit to the loop in the numbering by integral spin. -/
def vertex (r n : ℕ) : Fin (r+1) :=
  ⟨if n % 2 = 0 then min (n/2) r else r - n/2, by split <;> omega⟩

@[simp] theorem vertex_zero (r : ℕ) : vertex r 0 = 0 := by
  ext
  simp [vertex]

@[simp] theorem vertex_one (r : ℕ) : vertex r 1 = Fin.last r := by
  ext
  simp [vertex]

theorem vertex_loop (r : ℕ) : vertex r (r+1) = vertex r r := by
  ext
  simp only [vertex]
  split_ifs <;> omega

theorem vertex_surjective (i : J) : ∃ n ≤ r, vertex r n = i := by
  by_cases e : 2*i.val ≤ r
  · refine ⟨2*i.val, e, Fin.ext ?_⟩
    simp only [vertex]
    split <;> omega
  refine ⟨2*(r-i.val)+1, by omega, Fin.ext ?_⟩
  simp only [vertex]
  split <;> omega

private theorem neighbours_zero :
    univ.filter (fun j : J => step 0 j ≠ 0) = {Fin.last r} := by
  ext j
  rw [mem_filter, mem_singleton]
  by_cases h : j = Fin.last r
  · subst j
    simp [step]
  have hn : j.val ≠ r := fun e => h (Fin.ext e)
  have he : j.val ≠ r+1 := by omega
  simp [step, h, hn, he]

private theorem neighbours {n : ℕ} (h : n < r) :
    univ.filter (fun j : J => step (vertex r (n+1)) j ≠ 0) =
      {vertex r n, vertex r (n+2)} := by
  ext j
  rw [mem_filter]
  simp only [mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff,
    step, vertex]
  split_ifs <;> omega

private theorem different_neighbours {n : ℕ} (h : n < r) : vertex r n ≠ vertex r (n+2) := by
  simp only [ne_eq, Fin.ext_iff, vertex]
  split_ifs <;> omega

variable {K : Type*} [Field K] (a : Fin (r+1) → Fin (r+1) → Kˣ)

/-- Ratio on the outward step, including the last self-edge. -/
def forwardRatio (n : ℕ) : K :=
  (a (vertex r n) (vertex r (n+1)) : K) / a (vertex r (n+1)) (vertex r n)

theorem forwardRatio_ne_zero (n : ℕ) : forwardRatio a n ≠ 0 :=
  div_ne_zero (Units.ne_zero _) (Units.ne_zero _)

theorem forwardRatio_last : forwardRatio a r = 1 := by
  rw [forwardRatio, vertex_loop, div_self (Units.ne_zero _)]

/-- The row sum is the sum of the incoming reciprocal and outgoing ratio. -/
theorem forwardRatio_rec {δ : K}
    (row : ∀ i : J, ∑ j ∈ univ.filter (fun j => step i j ≠ 0), (a i j : K) / a j i = δ) :
    forwardRatio a 0 = δ ∧
      ∀ n < r, (forwardRatio a n)⁻¹ + forwardRatio a (n+1) = δ := by
  constructor
  · simpa only [forwardRatio, Nat.zero_add, vertex_zero, vertex_one, neighbours_zero, sum_singleton] using row 0
  intro n hn
  have e := row (vertex r (n+1))
  rw [neighbours hn, sum_pair (different_neighbours hn)] at e
  simp only [forwardRatio, inv_div]
  exact e

/-- All ratios are determined by the boundary value at the tensor unit. -/
theorem ratio_eq_of_row (b : J → J → Kˣ) {δ : K}
    (ha : ∀ i : J, ∑ j ∈ univ.filter (fun j => step i j ≠ 0), (a i j : K) / a j i = δ)
    (hb : ∀ i : J, ∑ j ∈ univ.filter (fun j => step i j ≠ 0), (b i j : K) / b j i = δ)
    (i j : J) (h : step i j ≠ 0) : (a i j : K) / a j i = (b i j : K) / b j i := by
  obtain ⟨p, f⟩ := forwardRatio_rec a ha
  obtain ⟨q, g⟩ := forwardRatio_rec b hb
  have eq (n : ℕ) (hn : n ≤ r) : forwardRatio a n = forwardRatio b n := by
    induction n with
    | zero => exact p.trans q.symm
    | succ n ih =>
      have e := (f n hn).trans (g n hn).symm
      rw [ih (by omega)] at e
      exact add_left_cancel e
  obtain ⟨n, hn, rfl⟩ := vertex_surjective i
  have mem : j ∈ univ.filter (fun j => step (vertex r n) j ≠ 0) :=
    mem_filter.mpr ⟨mem_univ _, h⟩
  cases n with
  | zero =>
    rw [vertex_zero, neighbours_zero, mem_singleton] at mem
    subst j
    simpa only [forwardRatio, Nat.zero_add, vertex_one] using eq 0 hn
  | succ n =>
    rw [neighbours hn, mem_insert, mem_singleton] at mem
    rcases mem with rfl | rfl
    · simpa only [forwardRatio, inv_div] using congrArg Inv.inv (eq n (by omega))
    exact eq (n+1) hn

end CatLib.SlTwo.Tadpole
