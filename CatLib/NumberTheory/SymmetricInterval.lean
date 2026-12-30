/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 17:01:16 +08:00
-/
module

public import Mathlib.Data.Int.Basic
public import Mathlib.Data.List.Range

/-! # The integers of bounded absolute value

This is the interval enumeration used in Ce Shen's monic factor search.
The list order also permits direct evaluation in finite moment bounds.
-/

@[expose] public section
namespace CatLib.SymmetricInterval

def interval (B : ℕ) : List ℤ :=
  (List.range (2*B+1)).map fun (i : ℕ) => (i:ℤ)-B

theorem mem_interval {B : ℕ} {z : ℤ} : z ∈ interval B ↔ z.natAbs ≤ B := by
  simp only [interval,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨k,h,rfl⟩
    omega
  · intro h
    exact ⟨(z+B).toNat,by omega,by omega⟩

theorem mem_of_bounds {r : ℕ} {i : ℤ} (h : -(r : ℤ) ≤ i) (h' : i ≤ r) : i ∈ interval r :=
  mem_interval.mpr (by omega)

end CatLib.SymmetricInterval
