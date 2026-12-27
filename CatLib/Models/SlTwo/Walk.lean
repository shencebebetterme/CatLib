/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
-/
module

public import CatLib.Models.SlTwo.Table

/-! # Counting walks with a unique boundary vertex

Both the fundamental alcove and its odd-level folding have a unique
path to each newly accessible vertex. The support descriptions may
depend on the parity of the length.
-/

@[expose] public section
namespace CatLib.SlTwo

theorem walk_count {J : Type*} [Fintype J] (step : J → J → ℕ)
    (reach fresh : ℕ → J → Prop)
    (parent : ∀ {n j}, reach (n+1) j → ∃ i, reach n i ∧ step i j = 1)
    (bounds : ∀ {n i j}, reach n i → step i j ≠ 0 →
      reach (n+1) j ∧ (fresh (n+1) j → fresh n i))
    (unique : ∀ {n i j}, fresh n i → fresh n j → i = j)
    (a : ℕ → J → ℕ)
    (base : ∀ i, (0 < a 0 i ↔ reach 0 i) ∧ (fresh 0 i → a 0 i = 1))
    (mul : ∀ n j, a (n+1) j = ∑ i, a n i * step i j)
    (start : ∀ {n i}, fresh n i → reach n i) (n : ℕ) (j : J) :
    (0 < a n j ↔ reach n j) ∧ (fresh n j → a n j = 1) := by
  classical
  induction n generalizing j with
  | zero => exact base j
  | succ n ih =>
    rw [mul]
    have prop (i : J) (nz : a n i * step i j ≠ 0) :=
      bounds ((ih i).1.mp (Nat.pos_of_ne_zero (left_ne_zero_of_mul nz))) (right_ne_zero_of_mul nz)
    constructor
    · constructor
      · intro p
        obtain ⟨i,_,nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero p.ne'
        exact (prop i nz).1
      · intro h
        obtain ⟨i,hi,hs⟩ := parent h
        exact lt_of_lt_of_le (show 0 < a n i * step i j by rw [hs,mul_one]; exact (ih i).1.mpr hi)
          (Finset.single_le_sum (f := fun i => a n i * step i j)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    · intro h
      obtain ⟨i,hi,hs⟩ := parent (start h)
      have e := (bounds hi (by rw [hs]; decide)).2 h
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i),hs,mul_one,(ih i).2 e]
      intro l _ ne
      by_contra nz
      exact ne (unique ((prop l nz).2 h) e)

end CatLib.SlTwo
