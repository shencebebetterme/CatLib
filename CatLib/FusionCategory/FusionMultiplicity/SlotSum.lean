/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:52:55 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.Associator

/-! # Summing the pentagon only over occupied slots -/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {I M k : Type} [DecidableEq I] [Fintype M] [DecidableEq M]
  [CommRing k] (N : Rules I M)

/-- Sum over the multiplicity indices of a single trivalent vertex. -/
def slotSum (a b c : I) (f : M → k) : k :=
  ∑ i, if N.allows a b c i then f i else 0

theorem slotSum_single {a b c : I} {i : M} (h : ∀ j, N.allows a b c j ↔ j = i) (f : M → k) :
    N.slotSum a b c f = f i := by
  simp [slotSum,h]

theorem slotSum_all {a b c : I} (h : ∀ j, N.allows a b c j) (f : M → k) :
    N.slotSum a b c f = ∑ i, f i := by
  simp [slotSum,h]

variable [Fintype I] {N} (R : N.Recoupling k)

/-- The three long-side slot sums and the single short-side sum in the pentagon. -/
theorem Recoupling.pentagon_slots (a b c d e x p z t : I) (i j r l m n : M) :
    (∑ y, N.slotSum b c y fun w => N.slotSum a y p fun q => N.slotSum y d t fun v =>
      R.F a b c p (x,i,j) (y,w,q) * R.F a y d e (p,q,r) (t,v,n) *
        R.F b c d t (y,w,v) (z,l,m)) =
    N.slotSum x z e fun g => R.F x c d e (p,j,r) (z,l,g) * R.F a b z e (x,i,g) (t,m,n) := by
  have h := R.pentagon a b c d e x p z t i j r l m n
  simp only [Path,Fintype.sum_prod_type] at h
  refine Eq.trans ?_ (h.trans ?_)
  · apply Finset.sum_congr rfl
    intro y _
    unfold slotSum
    simp only [Finset.ite_sum_zero]
    apply Finset.sum_congr rfl
    intro w _
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro v _
    split_ifs <;> try rfl
    all_goals
      symm
      by_contra ne
      have s := (R.supportF _ _ _ _ _ _ (left_ne_zero_of_mul (left_ne_zero_of_mul ne))).2
      have f := (R.supportF _ _ _ _ _ _ (right_ne_zero_of_mul ne)).1
      simp only [rightValid,leftValid,Bool.and_eq_true] at f s
      tauto
  · apply Finset.sum_congr rfl
    intro g _
    split
    · rfl
    · by_contra ne
      have h' := (R.supportF _ _ _ _ _ _ (left_ne_zero_of_mul ne)).2
      simp only [rightValid,Bool.and_eq_true] at h'
      tauto

/-- Many pentagons have a unique possible middle label, even though
there can be several different slots on each edge. -/
theorem Recoupling.pentagon_at (a b c d e x p z t : I) (i j r l m n : M)
    (y : I) (unique : ∀ y' w q v, N.allows b c y' w →
      N.allows a y' p q → N.allows y' d t v → y' = y) :
    (N.slotSum b c y fun w => N.slotSum a y p fun q => N.slotSum y d t fun v =>
      R.F a b c p (x,i,j) (y,w,q) * R.F a y d e (p,q,r) (t,v,n) *
        R.F b c d t (y,w,v) (z,l,m)) =
    N.slotSum x z e fun g => R.F x c d e (p,j,r) (z,l,g) * R.F a b z e (x,i,g) (t,m,n) := by
  rw [← R.pentagon_slots]
  symm
  apply Finset.sum_eq_single y
  · intro y' _ hy
    unfold slotSum
    apply Finset.sum_eq_zero
    intro w _
    split
    · apply Finset.sum_eq_zero
      intro q _
      split
      · apply Finset.sum_eq_zero
        intro v _
        split
        · exact (hy (unique _ _ _ _ (by assumption) (by assumption) (by assumption))).elim
        · rfl
      · rfl
    · rfl
  · simp

end CatLib.FusionMultiplicity.Rules
