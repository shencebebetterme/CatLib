/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.FusionRing.Table.Basic
public import Mathlib.Data.Fintype.Powerset

/-! # Recognizing based subrings in finite fusion tables -/

@[expose] public section

namespace CatLib.FusionTable

variable {n r : ℕ}

/-- Transport all the based-ring identities along a simultaneous permutation of the labels. -/
theorem Laws.relabel {t : CatLib.FusionTable n} {u d} (h : t.Laws u d) (e : Equiv.Perm (Fin n)) :
    Laws (fun i j k => t (e i) (e j) (e k)) (e.symm u) (fun i => e.symm (d (e i))) := by
  obtain ⟨left, right, inv, pairing, anti, assoc⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using fun i k => left (e i) (e k)
  · simpa using fun i k => right (e i) (e k)
  · intro i; simp [inv]
  · intro i j; simpa [Equiv.symm_apply_eq] using pairing (e i) (e j)
  · intro i j k; simpa using anti (e i) (e j) (e k)
  · intro i j k l
    rw [Equiv.sum_comp e (fun a => t (e i) (e j) a * t a (e k) (e l)),
      Equiv.sum_comp e (fun a => t (e j) (e k) a * t (e i) a (e l))]
    exact assoc _ _ _ _

/-- Frobenius reciprocity in basis coordinates. Associativity at the unit gives
cyclic symmetry, and reversing products converts it to the adjunction formula. -/
theorem Laws.reciprocity {t : CatLib.FusionTable n} {u d} (h : t.Laws u d) (i j k) :
    t i j k = t (d i) k j := by
  calc
    t i j k = t (d k) i (d j) := by simpa only [h.dual_involutive] using (h.coeff_cyclic (d k) i j).symm
    _ = t (d i) k j := by simpa only [h.dual_involutive] using h.dual_mul (d k) i (d j)

/-- The distinguished basis elements of a unital subring closed under duality. -/
def Closed (t : CatLib.FusionTable n) (u : Fin n) (d : Fin n → Fin n) (s : Finset (Fin n)) : Prop :=
  u ∈ s ∧ (∀ i ∈ s, d i ∈ s) ∧ (∀ i ∈ s, ∀ j ∈ s, ∀ k, t i j k ≠ 0 → k ∈ s)

instance (t : CatLib.FusionTable n) (u : Fin n) (d : Fin n → Fin n) (s : Finset (Fin n)) :
    Decidable (t.Closed u d s) := by unfold Closed; infer_instance

/-- A set generates if it is contained in no proper closed subset of the basis. -/
def Generates (t : CatLib.FusionTable n) (u : Fin n) (d : Fin n → Fin n) (s : Finset (Fin n)) :
    Prop := ∀ a, t.Closed u d a → s ⊆ a → a = Finset.univ

instance (t : CatLib.FusionTable n) (u : Fin n) (d : Fin n → Fin n) (s : Finset (Fin n)) :
    Decidable (t.Generates u d s) := by unfold Generates; infer_instance

/-- A unital embedding of one table as a based subring. The last condition prevents
products of two image simples from having any summand outside the image. -/
def Contains [NeZero n] [NeZero r] (t : CatLib.FusionTable n) (s : CatLib.FusionTable r) : Prop :=
  ∃ f : Fin r → Fin n, f 0 = 0 ∧ (∀ i j, f i = f j → i = j) ∧
    (∀ i j k, t (f i) (f j) (f k) = s i j k) ∧
    (∀ i j k, (∀ a, f a ≠ k) → t (f i) (f j) k = 0)

instance [NeZero n] [NeZero r] (t : CatLib.FusionTable n) (s : CatLib.FusionTable r) :
    Decidable (t.Contains s) := by unfold Contains; infer_instance

end CatLib.FusionTable
