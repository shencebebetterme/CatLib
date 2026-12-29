/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:22:47 +08:00
-/
module

public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.List.Range
public import Mathlib.Data.List.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Algebra.Group.Even
public import Mathlib.Tactic.Linarith

/-!
# Residue classes in quartic descent

Both quartic groups give the same congruence for the square of an
order-two Fourier coefficient. The cyclic case also uses residue classes
for the norm and the sum of two opposite pair products.
-/

@[expose] public section
namespace CatLib.RankFive.QuarticTrace

/-- A list containing every number at most `bound` congruent to `t`
modulo `d`. The last term may exceed the bound. -/
def progression (d bound t : ℕ) : List ℕ :=
  (List.range (bound/d+1)).map fun j => t%d+d*j

theorem mem_progression {d b t x : ℕ} (le : x ≤ b) (mod : x ≡ t [MOD d]) :
    x ∈ progression d b t := by
  apply List.mem_map.mpr
  refine ⟨x/d,List.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right le)),?_⟩
  change x%d = t%d at mod
  rw [← mod,Nat.mod_add_div]

/-- All nonsquares below `A²` in the residue class selected by (6.3). -/
def residues (g r A : ℕ) : List ℕ :=
  (progression (4*g) (A^2) (A^2-16*r^2)).filter fun u =>
    decide (u < A^2) && !(u.sqrt^2 == u)

theorem mem_residues {g r A u : ℕ} (large : 4*r ≤ A) (lt : u < A^2)
    (ns : ¬ IsSquare u) (congr : u+16*r^2 ≡ A^2 [MOD 4*g]) :
    u ∈ residues g r A := by
  have nz : u.sqrt^2 ≠ u := fun h => ns ⟨u.sqrt,by simpa only [sq] using h.symm⟩
  have le : 16*r^2 ≤ A^2 := by nlinarith
  rw [residues,List.mem_filter]
  refine ⟨mem_progression lt.le ?_,by simp [lt,nz]⟩
  apply Nat.ModEq.add_right_cancel' (16*r^2)
  rwa [Nat.sub_add_cancel le]

end CatLib.RankFive.QuarticTrace
