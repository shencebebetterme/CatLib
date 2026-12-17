/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.FusionRing.Table.Laws

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm

/-! # Structure constants of finite based rings

The arguments of a table are the left factor, the right factor, and the output.
The laws give the multiplication and duality identities on the integral basis.
-/

@[expose] public section

namespace CatLib

namespace FusionTable

variable {n : ℕ}

/-- An isomorphism of tables is a simultaneous relabeling of the three indices. -/
def Isomorphic (t s : FusionTable n) : Prop :=
  ∃ e : Equiv.Perm (Fin n), ∀ i j k, t i j k = s (e i) (e j) (e k)

instance (t s : FusionTable n) : Decidable (t.Isomorphic s) := by
  letI : Fintype (Equiv.Perm (Fin n)) := fintypePerm
  unfold Isomorphic
  infer_instance

/-- The squared norm of the structure tensor helps discard impossible relabelings. -/
def normSq (t : FusionTable n) : ℕ := ∑ i, ∑ j, ∑ k, t i j k ^ 2

theorem Isomorphic.normSq_eq {s t : FusionTable n} (h : s.Isomorphic t) :
    s.normSq = t.normSq := by
  obtain ⟨e, he⟩ := h
  unfold normSq
  apply Fintype.sum_equiv e
  intro i
  apply Fintype.sum_equiv e
  intro j
  apply Fintype.sum_equiv e
  intro k
  rw [he]

/-- The largest structure constant in the multiplication table. -/
def multiplicity (t : FusionTable n) : ℕ :=
  Finset.univ.sup fun i => Finset.univ.sup fun j => Finset.univ.sup fun k => t i j k

/-- A simple is invertible when its product with its dual is the unit alone. -/
def invertibleCount (t : FusionTable n) (u : Fin n) (dual : Fin n → Fin n) : ℕ :=
  (Finset.univ.filter fun i => ∀ k, t i (dual i) k = if k = u then 1 else 0).card

/-- Count simples isomorphic to their own dual. -/
def selfDualCount (dual : Fin n → Fin n) : ℕ :=
  (Finset.univ.filter fun i => dual i = i).card

end FusionTable
end CatLib
