/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 03:39:23 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiagonalBound
public import CatLib.FusionCategory.Frobenius.PrimeNeighbors

/-! # Strand bounds from neighboring twists

Each successive short twist fails to commute with the next twist,
which commutes with every earlier one. This proves independence
together with the identity. Taking every second twist gives a
commuting family, diagonalizable in the periodic case.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Motion
open Module Profile ArtinBraid ColoredBraid Sphere
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {I : Type*} {n : ℕ} {w : Fin n → I} {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (stabilizer w) V)

def family (s : ℕ) {k : ℕ} (i : Fin (k+1)) : End ℂ V :=
  if i.val = 0 then 1 else shortTwist ρ ((i.val-1)*s)

variable {ρ} [FiniteDimensional ℂ V] [Nontrivial V] (active : Active ρ n)
    (simple : SimpleMotions ρ)
include active simple

theorem independent {s k : ℕ} (pos : 0 < s) (le : (k-1)*s + 3 ≤ n) :
    LinearIndependent ℂ (family ρ s (k := k)) := by
  apply independent_of_commutators _ (by simp [family])
  intro i ni
  let t := (i.val-1)*s
  have hi : i.val ≠ 0 := fun e => ni (Fin.ext e)
  have b : t+3 ≤ n :=
    le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right s (by omega)) _) le
  refine ⟨shortTwist ρ (t+1),?_,fun j ji => ?_⟩
  · rw [family,ite_eq_right hi]
    exact short_chain simple active b
  unfold family
  split
  · exact Commute.one_left _
  have lt : (j.val-1)*s < t := Nat.mul_lt_mul_of_pos_right (by omega) pos
  exact short_apart (by omega) (by omega)

theorem strand_bound : n ≤ (finrank ℂ V)^2 + 1 := by
  by_contra! h
  have pos := finrank_pos (R := ℂ) (M := V)
  have l := independent active simple (s := 1) (k := (finrank ℂ V)^2)
    one_pos (by rw [Nat.mul_one]; have : 0 < (finrank ℂ V)^2 := pow_pos pos _; omega)
  have c := l.fintype_card_le_finrank
  rw [Fintype.card_fin,finrank_linearMap,← sq] at c
  omega

theorem strand_bound_periodic (per : ∀ g ∈ twists (stabilizer w), Periodic ρ g) :
    n ≤ 2 * finrank ℂ V := by
  by_contra! h
  have pos := finrank_pos (R := ℂ) (M := V)
  let d := finrank ℂ V
  have ind := independent active simple (s := 2) (k := d) (by decide) (by unfold d; omega)
  have aux (i j : Fin (d+1)) (e : i < j) : Commute (family ρ 2 i) (family ρ 2 j) := by
    unfold family
    split
    · exact Commute.one_left _
    split
    · exact Commute.one_right _
    exact short_apart (by omega) (by unfold d at *; omega)
  have comm : Pairwise fun i j : Fin (d+1) => Commute (family ρ 2 i) (family ρ 2 j) := by
    intro i j e
    rcases e.lt_or_gt with l|l
    · exact aux i j l
    exact (aux j i l).symm
  have p (i : Fin (d+1)) : ∃ m : ℕ, 0 < m ∧ family ρ 2 i ^ m = 1 := by
    unfold family
    split
    · exact ⟨1,one_pos,pow_one _⟩
    let t := (i.val-1)*2
    have b : t+2 ≤ n := by unfold t; unfold d at *; omega
    obtain ⟨m,hm,e⟩ := per (arc w t (t+2)) (arc_disk (by omega) b)
    exact ⟨m,hm,by rw [map_pow] at e; exact e⟩
  have c := diagonal_bound _ ind comm p
  rw [Fintype.card_fin] at c
  exact (Nat.not_succ_le_self d) c

end CatLib.Frobenius.External.Motion
