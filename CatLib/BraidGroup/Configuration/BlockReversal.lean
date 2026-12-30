/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 17:37:53 +08:00
-/
module

public import CatLib.BraidGroup.Configuration.IntermediateGroup
public import CatLib.BraidGroup.Garside.Invariants

/-! # Reversing an interval of strands

We index a nonempty interval by the first point and the number of gaps.
The permutation braid of the reversal is the positive half twist on that
interval. The proof adds one strand at a time, checking at each adjacent
swap that the two strands still occur in their original order.
-/

@[expose] public section
noncomputable section
namespace CatLib.PlaneConfiguration
open ArtinBraid Equiv Garside.Perm

variable {n k d : ℕ}

def blockHalf (n k d : ℕ) : GroupOn n :=
  Garside.halfTwist (fun i => adjacent n (k+i)) d

def reversal (n k d : ℕ) : Perm (Fin n) :=
  endpointPerm n (blockHalf n k d)

theorem blockFamily (h : k + d < n) :
    Garside.ArtinFamily (fun i => adjacent n (k+i)) d where
  comm i j hij _ := (adjacent_far n _ _ (by omega)).eq
  braid i hi := adjacent_braid n (k+i) (by omega)

private theorem cycle_val (h : k + d < n) (x : Fin n) :
    (endpointPerm n (Garside.ascProd (fun i => adjacent n (k+i)) d) x).val =
      if k ≤ x.val ∧ x.val < k+d then x.val + 1 else if x.val = k+d then k else x.val := by
  induction d generalizing x with
  | zero =>
    rw [Garside.ascProd_zero, map_one, Perm.one_apply]
    split_ifs <;> omega
  | succ d ih =>
    rw [Garside.ascProd_succ, map_mul, Perm.mul_apply, ih (by omega),
      endpointPerm_adjacent_apply_val (by omega)]
    split_ifs <;> omega

theorem reversal_val (h : k + d < n) (x : Fin n) :
    (reversal n k d x).val =
      if k ≤ x.val ∧ x.val ≤ k+d then 2*k+d-x.val else x.val := by
  unfold reversal blockHalf
  induction d generalizing x with
  | zero =>
    rw [Garside.halfTwist_zero, map_one, Perm.one_apply]
    split_ifs <;> omega
  | succ d ih =>
    rw [Garside.halfTwist_succ, map_mul, Perm.mul_apply, cycle_val h, ih (by omega)]
    split_ifs <;> omega

theorem reversal_inv (h : k + d < n) : (reversal n k d)⁻¹ = reversal n k d := by
  apply inv_eq_of_mul_eq_one_right
  ext x
  rw [Perm.mul_apply, Perm.one_apply, reversal_val h, reversal_val h]
  split_ifs <;> omega

private theorem geometric_descending (h : k + d < n) (p : Perm (Fin n))
    (hp : ∀ j : Fin n, k ≤ j.val → j.val < k+d → p j < p ⟨k+d,h⟩) :
    let b := Garside.descProd (fun i => adjacent n (k+i)) d
    geometric (p * endpointPerm n b) = geometric p * artinLoops n b := by
  dsimp only
  induction d generalizing p with
  | zero => simp [Garside.descProd_zero]
  | succ d ih =>
    cases n with
    | zero => omega
    | succ m =>
      let i : Fin m := ⟨k+d, by omega⟩
      have ha : adjacent (m+1) (k+d) = GroupOn.σ (n := m+1) i := GroupOn.adjacent_of_lt (by omega)
      have he : endpointPerm (m+1) (GroupOn.σ (n := m+1) i) = adjSwap i := by
        ext x
        rw [GroupOn.endpointPerm_σ_apply_val, adjSwap_val]
      have hl : artinLoops (m+1) (GroupOn.σ (n := m+1) i) = geometric (adjSwap i) := realize_generator i
      have hi : p i.castSucc < p i.succ := hp _ (by simp [i]) (by simp [i])
      rw [Garside.descProd_succ, ha, map_mul, map_mul, he, hl, ← mul_assoc,
        ih (by omega), geometric_mul_adjSwap hi, mul_assoc]
      intro j _ hj
      have hj' : adjSwap i j = j := by
        apply Fin.ext
        rw [adjSwap_val]
        dsimp [i]
        split_ifs <;> omega
      rw [Perm.mul_apply, Perm.mul_apply, hj']
      change p j < p (adjSwap i i.castSucc)
      simpa only [adjSwap_castSucc] using! hp j ‹k ≤ j.val› (by omega)

theorem geometric_reversal (h : k + d < n) :
    geometric (reversal n k d) = artinLoops n (blockHalf n k d) := by
  induction d with
  | zero => simp [reversal, blockHalf, Garside.halfTwist_zero]
  | succ d ih =>
    have hd : k + d < n := by omega
    have e : blockHalf n k (d+1) = blockHalf n k d *
        Garside.descProd (fun i => adjacent n (k+i)) (d+1) :=
      (blockFamily h).halfTwist_succ_eq_mul_descProd le_rfl
    rw [reversal, e, map_mul, map_mul, ← show reversal n k d = endpointPerm n (blockHalf n k d) from rfl,
      geometric_descending h (reversal n k d), ih hd]
    intro j h₁ h₂
    rw [Fin.lt_def, reversal_val hd, reversal_val hd]
    dsimp only
    split_ifs <;> omega

end CatLib.PlaneConfiguration
