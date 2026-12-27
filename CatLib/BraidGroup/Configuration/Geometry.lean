/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:26:43 +08:00
-/
module

public import CatLib.BraidGroup.Configuration.Reduction

/-! # Artin relations for the chamber loops

Crossing a wall between two adjacent chambers adds a generator to a permutation braid
if those two strands have not yet crossed. The commutation and braid relations follow by
computing two minimal galleries ending at the same permutation.
-/

@[expose] public section

open Equiv CatLib.Garside.Perm CatLib.ArtinBraid

namespace CatLib.PlaneConfiguration

noncomputable section

variable {m : ℕ} {p : Perm (Fin (m+1))} {i j : Fin m}

@[simp] theorem geometric_one {n : ℕ} : geometric (1 : Perm (Fin n)) = 1 := by
  have he := arc_eq (admits_one (vertical n))
  simpa using he.symm

theorem geometric_mul_adjSwap (h : p i.castSucc < p i.succ) :
    geometric (p * adjSwap i) = geometric p * geometric (adjSwap i) := by
  let rank (k : Fin (m+1)) := if k.val = i.val + 1 then i.val else k.val
  let a : Unordered (m+1) := {
    val := fun k => ⟨rank k,(p k).val⟩
    property := by
      intro k l hkl
      apply key_lt_iff.mpr
      change (rank k : ℝ) < rank l ∨ (rank k : ℝ) = rank l ∧ ((p k).val : ℝ) < (p l).val
      simp only [Nat.cast_lt, Nat.cast_inj]
      by_cases he : k = i.castSucc ∧ l = i.succ
      · obtain ⟨rfl,rfl⟩ := he
        exact .inr ⟨by simp [rank],h⟩
      · left
        simp only [rank, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at *
        split_ifs <;> omega }
  have ha : Refines (vertical (m+1)).val a.val p⁻¹ := by
    refine ⟨fun k l h => False.elim (lt_irrefl _ h), fun k l h => ?_⟩
    simpa [a] using (show (k.val : ℝ) < l.val from h)
  have hb : Admits a.val (adjSwap i) := by
    intro k l hkl
    change (rank k : ℝ) ≤ rank l
    rw [Nat.cast_le]
    simp only [rank, Fin.lt_def, adjSwap_val] at *
    split_ifs at * <;> omega
  simpa only [arc_eq, mul_inv_rev, inv_inv, adjSwap_inv] using arc_mul ha hb

private lemma geometric_two (h : i ≠ j) :
    geometric (adjSwap i * adjSwap j) = geometric (adjSwap i) * geometric (adjSwap j) :=
  geometric_mul_adjSwap (adjSwap_lt_adjSwap (by simp [Fin.lt_def]) (by
    simp [Fin.ext_iff] at h ⊢; omega))

theorem geometric_rel : BraidRel (fun i : Fin m => geometric (adjSwap i)) where
  comm i j h := by
    have hij : i ≠ j := by omega
    rw [← geometric_two hij, ← geometric_two hij.symm, adjSwap_comm h]
  braid i j h := by
    have hij : i ≠ j := by omega
    rw [← geometric_two hij, ← geometric_two hij.symm, ← geometric_mul_adjSwap,
      ← geometric_mul_adjSwap, adjSwap_braid h] <;>
      simp only [Fin.lt_def, Perm.mul_apply, Fin.val_castSucc, Fin.val_succ, adjSwap_val] <;>
      split_ifs <;> omega

/-- The homomorphism sending the generators to the geometric half twists. -/
def realize (m : ℕ) : GroupOn (m+1) →* Loops (m+1) :=
  GroupOn.lift (fun i : Fin m => geometric (adjSwap i))
    geometric_rel.comm geometric_rel.braid

@[simp] theorem realize_generator (i : Fin m) :
    realize m (GroupOn.σ i) = geometric (adjSwap i) := by simp [realize]

theorem realize_liftPerm (p : Perm (Fin (m+1))) :
    realize m (liftPerm p) = geometric p := by
  by_cases h : p = 1
  · subst p; simp [liftPerm,permBraid_one generatorRel]
  obtain ⟨i,hi⟩ := exists_descent_of_ne_one h
  have hk : (p * adjSwap i) i.castSucc < (p * adjSwap i) i.succ := by simpa using hi
  have hmul : liftPerm ((p * adjSwap i) * adjSwap i) =
      liftPerm (p * adjSwap i) * GroupOn.σ (n := m+1) i := by
    unfold liftPerm
    rw [permBraid_mul generatorRel (by
      rw [invCount_adjSwap,invCount_mul_adjSwap_of_lt hk]), permBraid_adjSwap generatorRel]
  have he := (congrArg (realize m) hmul)
  rw [map_mul,realize_generator,realize_liftPerm (p * adjSwap i), ← geometric_mul_adjSwap hk] at he
  simpa [mul_assoc] using he
termination_by invCount p
decreasing_by have := invCount_mul_adjSwap_of_gt hi; omega

end
end CatLib.PlaneConfiguration
