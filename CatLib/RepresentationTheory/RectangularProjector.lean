/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:15:40 +08:00
-/
module

public import CatLib.RepresentationTheory.RectangularSpecht
public import Mathlib.Combinatorics.Enumerative.Partition.Basic

/-! # The partition and primitive projector of a rectangular tableau -/

@[expose] public section
noncomputable section
namespace CatLib.RectangularTableau
open Equiv
open scoped MonoidAlgebra
variable (k : Type*) [Field k] [CharZero k] (m n : ℕ)

/-- The rectangle has `m` equal parts of size `n`. In width zero use the
empty partition, so the definition is available for every pair of sizes. -/
def shape : Nat.Partition (m*n) :=
  Nat.Partition.ofSums _ (Multiset.replicate m n) (by simp)

theorem shape_parts (h : 0 < n) : (shape m n).parts = Multiset.replicate m n := by
  simp [shape, Nat.Partition.ofSums, Multiset.mem_replicate, h.ne']

local notation "G" => Perm (Box m n)

/-- The primitive projector associated with the rectangular tableau. -/
def projector : k[G] := (normalize k m n).choose • young k m n

theorem projector_young : projector k m n * young k m n = young k m n := by
  rw [projector, smul_mul_assoc]
  exact (normalize k m n).choose_spec

theorem young_projector : young k m n * projector k m n = young k m n := by
  rw [projector, mul_smul_comm]
  exact (normalize k m n).choose_spec

theorem projector_mem : projector k m n ∈ specht k m n := by
  rw [projector, Algebra.smul_def]
  exact Ideal.mul_mem_left _ _ (young_mem k m n)

theorem mul_projector (x : specht k m n) : x.val * projector k m n = x.val := by
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton'.mp x.property
  rw [← ha, mul_assoc, young_projector]

theorem projector_idem : projector k m n * projector k m n = projector k m n :=
  mul_projector k m n ⟨_,projector_mem k m n⟩

end CatLib.RectangularTableau
