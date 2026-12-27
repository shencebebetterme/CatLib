/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Braid/DeleteStrand.
-/
module

public import CatLib.BraidGroup.Positive
public import CatLib.BraidGroup.Pure.Factors
public import Mathlib.Algebra.Group.Submonoid.BigOperators

@[expose] public section

/-!
# Deleting a strand of a braid

The strand that starts at a given position of a braid word is followed through the word; the
crossings in which it takes part are dropped and the other crossings are renumbered.  This gives
an action of the braid group on `n + 1` strands on pairs of a position and a braid on `n`
strands.  On pure braids, deleting the last strand is the projection of the combing, so this
projection takes positive pure braids to positive pure braids.

## Main definitions

* `CatLib.ArtinBraid.deleteHom n`: the action.

## Main results

* `CatLib.ArtinBraid.combing_right_mem_positiveSubmonoid`: forgetting the last strand preserves positivity.
-/

namespace CatLib.ArtinBraid

open GroupOn Combing

variable {n : ℕ}

/-- What is left of the crossing of the positions `i` and `i + 1` when the strand at the
position `p` is deleted. -/
def deletedGen (n i p : ℕ) : GroupOn n :=
  if p = i ∨ p = i + 1 then 1 else adjacent n (if p < i then i - 1 else i)

/-- The step of one crossing: the tracked position moves and the crossing that is left is
appended on the right. -/
def deleteStep (n : ℕ) (i : Fin (n + 1 - 1)) : Equiv.Perm (Fin (n + 1) × GroupOn n) where
  toFun x := (endpointPerm (n + 1) (σ i) x.1, x.2 * deletedGen n i x.1)
  invFun x := (endpointPerm (n + 1) (σ i) x.1,
    x.2 * (deletedGen n i (endpointPerm (n + 1) (σ i) x.1))⁻¹)
  left_inv x := by
    simp [endpointPerm_σ_eq_swap, mul_assoc]
  right_inv x := by
    simp [endpointPerm_σ_eq_swap, mul_assoc]

/-- The transposition of `i` and `i + 1` on the natural numbers. -/
def natSwap (i p : ℕ) : ℕ := if p = i then i + 1 else if p = i + 1 then i else p

/-- The transposition moves `i` to `i + 1`. -/
theorem natSwap_left (i : ℕ) : natSwap i i = i + 1 := ite_eq_left rfl

/-- The transposition moves `i + 1` to `i`. -/
theorem natSwap_right (i : ℕ) : natSwap i (i + 1) = i := by
  rw [natSwap, ite_eq_right (by omega), ite_eq_left rfl]

/-- The transposition fixes the other numbers. -/
theorem natSwap_of_ne {i p : ℕ} (h : p ≠ i) (h' : p ≠ i + 1) : natSwap i p = p := by
  rw [natSwap, ite_eq_right h, ite_eq_right h']

/-- A crossing of the deleted strand at its left position leaves nothing. -/
theorem deletedGen_left (i : ℕ) : deletedGen n i i = 1 := ite_eq_left (Or.inl rfl)

/-- A crossing of the deleted strand at its right position leaves nothing. -/
theorem deletedGen_right (i : ℕ) : deletedGen n i (i + 1) = 1 := ite_eq_left (Or.inr rfl)

/-- A crossing to the right of the deleted strand moves one position to the left. -/
theorem deletedGen_of_lt {i p : ℕ} (h : p < i) : deletedGen n i p = adjacent n (i - 1) := by
  rw [deletedGen, ite_eq_right (by omega), ite_eq_left h]

/-- A crossing to the left of the deleted strand keeps its position. -/
theorem deletedGen_of_gt {i p : ℕ} (h : i + 1 < p) : deletedGen n i p = adjacent n i := by
  rw [deletedGen, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- What is left of two crossings that are not neighbours does not depend on their order. -/
theorem deletedGen_comm {i j : ℕ} (h : i + 2 ≤ j) (p : ℕ) :
    deletedGen n i p * deletedGen n j (natSwap i p) =
      deletedGen n j p * deletedGen n i (natSwap j p) := by
  have hc := (adjacent_far n i (j - 1))
  rcases (by omega : p < i ∨ p = i ∨ p = i + 1 ∨ (i + 1 < p ∧ p < j) ∨ p = j ∨ p = j + 1 ∨
      j + 1 < p) with hp | rfl | rfl | ⟨hp, hp'⟩ | rfl | rfl | hp
  · rw [natSwap_of_ne (by omega) (by omega), natSwap_of_ne (by omega) (by omega),
      deletedGen_of_lt hp, deletedGen_of_lt (by omega)]
    exact (adjacent_far n _ _ (by omega)).eq
  · rw [natSwap_left, natSwap_of_ne (by omega) (by omega), deletedGen_left,
      deletedGen_of_lt (by omega), deletedGen_of_lt (by omega), one_mul, mul_one]
  · rw [natSwap_right, natSwap_of_ne (by omega) (by omega), deletedGen_right,
      deletedGen_of_lt (by omega), deletedGen_of_lt (by omega), one_mul, mul_one]
  · rw [natSwap_of_ne (by omega) (by omega), natSwap_of_ne (by omega) (by omega),
      deletedGen_of_gt hp, deletedGen_of_lt hp']
    exact (hc (by omega)).eq
  · rw [natSwap_left, natSwap_of_ne (by omega) (by omega), deletedGen_left,
      deletedGen_of_gt (by omega), deletedGen_of_gt (by omega), one_mul, mul_one]
  · rw [natSwap_right, natSwap_of_ne (by omega) (by omega), deletedGen_right,
      deletedGen_of_gt (by omega), deletedGen_of_gt (by omega), one_mul, mul_one]
  · rw [natSwap_of_ne (by omega) (by omega), natSwap_of_ne (by omega) (by omega),
      deletedGen_of_gt (by omega), deletedGen_of_gt hp]
    exact (adjacent_far n _ _ (by omega)).eq

/-- What is left of the two sides of a braid relation is equal. -/
theorem deletedGen_braid {i : ℕ} (h : i + 1 < n) {p : ℕ} (hp : p ≤ n) :
    deletedGen n i p * deletedGen n (i + 1) (natSwap i p) *
        deletedGen n i (natSwap (i + 1) (natSwap i p)) =
      deletedGen n (i + 1) p * deletedGen n i (natSwap (i + 1) p) *
        deletedGen n (i + 1) (natSwap i (natSwap (i + 1) p)) := by
  rcases (by omega : p < i ∨ p = i ∨ p = i + 1 ∨ p = i + 2 ∨ i + 2 < p) with
    hlt | rfl | rfl | rfl | hgt
  · simp only [natSwap_of_ne (i := i) (p := p) (by omega) (by omega),
      natSwap_of_ne (i := i + 1) (p := p) (by omega) (by omega),
      deletedGen_of_lt (n := n) (i := i) hlt,
      deletedGen_of_lt (n := n) (i := i + 1) (p := p) (by omega)]
    have hb := (artinFamily_adjacent n).braid (i - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at hb
    exact hb
  · rw [natSwap_left, natSwap_left, natSwap_of_ne (i := p + 1) (p := p) (by omega) (by omega),
      natSwap_left, deletedGen_left, deletedGen_left,
      deletedGen_of_gt (i := p) (p := p + 1 + 1) (by omega),
      deletedGen_of_lt (i := p + 1) (p := p) (by omega), Nat.add_sub_cancel]
    simp
  · rw [natSwap_right, natSwap_of_ne (i := i + 1) (p := i) (by omega) (by omega), natSwap_left,
      natSwap_of_ne (i := i) (p := i + 1 + 1) (by omega) (by omega), deletedGen_right,
      deletedGen_left, deletedGen_left, deletedGen_of_lt (i := i + 1) (p := i) (by omega),
      deletedGen_of_gt (i := i) (p := i + 1 + 1) (by omega), deletedGen_right,
      Nat.add_sub_cancel]
  · rw [natSwap_of_ne (i := i) (p := i + 1 + 1) (by omega) (by omega), natSwap_right,
      natSwap_right, deletedGen_of_gt (i := i) (p := i + 1 + 1) (by omega), deletedGen_right,
      deletedGen_right, deletedGen_of_lt (i := i + 1) (p := i) (by omega), Nat.add_sub_cancel]
    simp
  · simp only [natSwap_of_ne (i := i) (p := p) (by omega) (by omega),
      natSwap_of_ne (i := i + 1) (p := p) (by omega) (by omega),
      deletedGen_of_gt (n := n) (i := i) (p := p) (by omega),
      deletedGen_of_gt (n := n) (i := i + 1) (p := p) (by omega)]
    exact (artinFamily_adjacent n).braid i (by omega)

/-- The steps of crossings that are not neighbours commute. -/
theorem deleteStep_comm (i j : Fin (n + 1 - 1)) (h : i.val + 2 ≤ j.val) :
    deleteStep n j * deleteStep n i = deleteStep n i * deleteStep n j := by
  refine Equiv.ext fun x => Prod.ext
    (congrArg (fun e : Equiv.Perm (Fin (n + 1)) => e x.1) (by simpa only [map_mul] using congrArg (endpointPerm (n + 1)) (σ_comm (i := i) (j := j) h).symm)) ?_
  have key := deletedGen_comm (n := n) h x.1.val
  simp only [Equiv.Perm.mul_apply, deleteStep, Equiv.coe_fn_mk, endpointPerm_σ_apply_val]
  simp only [natSwap] at key
  rw [mul_assoc, mul_assoc, key]

/-- The steps of neighbouring crossings satisfy the braid relation. -/
theorem deleteStep_braid (i j : Fin (n + 1 - 1)) (h : i.val + 1 = j.val) :
    deleteStep n i * deleteStep n j * deleteStep n i =
      deleteStep n j * deleteStep n i * deleteStep n j := by
  refine Equiv.ext fun x => Prod.ext
    (congrArg (fun e : Equiv.Perm (Fin (n + 1)) => e x.1) (by simpa only [map_mul] using congrArg (endpointPerm (n + 1)) (σ_braid (i := i) (j := j) h))) ?_
  obtain ⟨j, hj⟩ := j
  obtain rfl : j = i.val + 1 := h.symm
  have key := deletedGen_braid (n := n) (i := i.val) (by omega) (p := x.1.val) (by omega)
  simp only [Equiv.Perm.mul_apply, deleteStep, Equiv.coe_fn_mk, endpointPerm_σ_apply_val]
  simp only [natSwap] at key
  simp only [mul_assoc] at key ⊢
  exact congrArg (x.2 * ·) key

/-- Deleting a strand: the action of the braid group on pairs of a tracked position and a braid
on one strand less. -/
def deleteHom (n : ℕ) : GroupOn (n + 1) →* (Equiv.Perm (Fin (n + 1) × GroupOn n))ᵐᵒᵖ :=
  GroupOn.lift (fun i => MulOpposite.op (deleteStep n i))
    (fun i j h => by
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, deleteStep_comm i j h])
    (fun i j h => by
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_mul,
        ← MulOpposite.op_mul, ← mul_assoc, ← mul_assoc, deleteStep_braid i j h])

/-- The action of one generator. -/
theorem unop_deleteHom_gen {k : ℕ} (h : k < n + 1 - 1) (x : Fin (n + 1) × GroupOn n) :
    (deleteHom n (adjacent (n + 1) k)).unop x = deleteStep n ⟨k, h⟩ x := by
  rw [adjacent_of_lt h, deleteHom, GroupOn.lift_σ, MulOpposite.unop_op]

/-- The strand that starts at the last position of a braid on `n` strands with a straight strand
added stays there, and deleting it gives back the braid. -/
theorem unop_deleteHom_inclSucc (β : GroupOn n) (x : GroupOn n) :
    (deleteHom n (inclSucc n β)).unop (Fin.last n, x) = (Fin.last n, x * β) := by
  have step : ∀ k, (hk : k < n - 1) → ∀ y,
      deleteStep n ⟨k, by omega⟩ (Fin.last n, y) = (Fin.last n, y * adjacent n k) := by
    intro k hk y
    simp only [deleteStep, Equiv.coe_fn_mk, deletedGen, Fin.val_last]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    refine Prod.ext (Fin.ext ?_) rfl
    simp only [endpointPerm_σ_apply_val, Fin.val_last]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  induction β using gen_induction generalizing x with
  | one => simp
  | mul_gen g i hi ih =>
    rw [map_mul, map_mul, MulOpposite.unop_mul, Equiv.Perm.mul_apply, ih, inclSucc_gen hi,
      unop_deleteHom_gen (by omega), step i hi, mul_assoc]
  | mul_gen_inv g i hi ih =>
    rw [map_mul, map_mul, MulOpposite.unop_mul, Equiv.Perm.mul_apply, ih, map_inv, map_inv,
      MulOpposite.unop_inv, Equiv.Perm.inv_eq_iff_eq, inclSucc_gen hi,
      unop_deleteHom_gen (by omega), step i hi, mul_assoc, inv_mul_cancel_right]

/-- The strand `k + d + 1` makes a full turn around the strand `k` in `A_{k, k+d+1}`, so
deleting it leaves the trivial braid. -/
theorem unop_deleteHom_pureGen (k d : ℕ) (h : k + d + 1 ≤ n) (x : GroupOn n) :
    (deleteHom n (pureGen (adjacent (n + 1)) k d)).unop (⟨k + d + 1, by omega⟩, x) =
      (⟨k + d + 1, by omega⟩, x) := by
  induction d generalizing x with
  | zero =>
    rw [pureGen_zero, map_mul, MulOpposite.unop_mul, Equiv.Perm.mul_apply,
      unop_deleteHom_gen (by omega), unop_deleteHom_gen (by omega)]
    simp [deleteStep, deletedGen, endpointPerm_σ_eq_swap]
  | succ d ih =>
    have e1 : deleteStep n ⟨k + d + 1, by omega⟩ (⟨k + (d + 1) + 1, by omega⟩, x) =
        (⟨k + d + 1, by omega⟩, x) := by
      simp only [deleteStep, Equiv.coe_fn_mk, deletedGen]
      rw [ite_eq_left (by omega), mul_one]
      refine Prod.ext (Fin.ext ?_) rfl
      rw [endpointPerm_σ_apply_val]
      simp only
      split_ifs <;> omega
    rw [pureGen_succ, map_mul, map_mul, map_inv, MulOpposite.unop_mul, MulOpposite.unop_mul,
      MulOpposite.unop_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      unop_deleteHom_gen (by omega), e1, ih (by omega), Equiv.Perm.inv_eq_iff_eq,
      unop_deleteHom_gen (by omega), e1]

/-- Deleting the last strand of a braid of the free subgroup of the last strand leaves the
trivial braid. -/
theorem unop_deleteHom_freeToBraid (u : FreeGroup (Fin n)) (x : GroupOn n) :
    (deleteHom n (freeToBraid n u)).unop (Fin.last n, x) = (Fin.last n, x) := by
  induction u using FreeGroup.induction_on generalizing x with
  | one => simp
  | of k =>
    have hk := k.isLt
    rw [freeToBraid_of]
    have h := unop_deleteHom_pureGen (n := n) k.val (n - k.val - 1) (by omega) x
    have e : (⟨k.val + (n - k.val - 1) + 1, by omega⟩ : Fin (n + 1)) = Fin.last n :=
      Fin.ext (by simp only [Fin.val_last]; omega)
    rwa [e] at h
  | inv_of k ih =>
    rw [map_inv, map_inv, MulOpposite.unop_inv, Equiv.Perm.inv_eq_iff_eq, ih]
  | mul g h hg hh =>
    rw [map_mul, map_mul, MulOpposite.unop_mul, Equiv.Perm.mul_apply, hg, hh]

/-- On pure braids, deleting the last strand is the projection of the combing. -/
theorem unop_deleteHom_of_pure (β : ↥((endpointPerm (n + 1)).ker)) :
    (deleteHom n (β : GroupOn (n + 1))).unop (Fin.last n, 1) =
      (Fin.last n, ((combing n β).right : GroupOn n)) := by
  conv_lhs => rw [eq_freeToBraid_mul_inclSucc β]
  rw [map_mul, MulOpposite.unop_mul, Equiv.Perm.mul_apply, unop_deleteHom_freeToBraid,
    unop_deleteHom_inclSucc, one_mul]

/-- Deleting a strand of a positive braid leaves a positive braid. -/
theorem deleteHom_mem_positiveSubmonoid {β : GroupOn (n + 1)}
    (hβ : β ∈ positiveSubmonoid (n + 1)) (p : Fin (n + 1)) {x : GroupOn n}
    (hx : x ∈ positiveSubmonoid n) :
    ((deleteHom n β).unop (p, x)).2 ∈ positiveSubmonoid n := by
  rw [positiveSubmonoid] at hβ
  induction hβ using Submonoid.closure_induction generalizing p x with
  | mem b hb =>
    obtain ⟨i, rfl⟩ := hb
    rw [← adjacent_of_lt i.isLt, unop_deleteHom_gen i.isLt]
    refine mul_mem hx ?_
    unfold deletedGen adjacent
    split_ifs <;> first | exact one_mem _ | exact Submonoid.subset_closure ⟨_, rfl⟩
  | one => simpa using hx
  | mul a b _ _ ha hb =>
    rw [map_mul, MulOpposite.unop_mul, Equiv.Perm.mul_apply]
    exact hb _ (ha p hx)

/-- Forgetting the last strand takes positive pure braids to positive pure braids. -/
theorem combing_right_mem_positiveSubmonoid {β : ↥((endpointPerm (n + 1)).ker)}
    (hβ : (β : GroupOn (n + 1)) ∈ positiveSubmonoid (n + 1)) :
    ((combing n β).right : GroupOn n) ∈ positiveSubmonoid n := by
  have h := deleteHom_mem_positiveSubmonoid hβ (Fin.last n) (x := 1) (one_mem _)
  rwa [unop_deleteHom_of_pure] at h

end CatLib.ArtinBraid
