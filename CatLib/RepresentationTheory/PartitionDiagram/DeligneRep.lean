/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:15:38 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.CompletedFunctor
public import CatLib.RepresentationTheory.PartitionDiagram.Specialization

/-! # Deligne's interpolation of symmetric groups

First take formal finite sums of rows of points, then split idempotents.
Specialization is full, but even on a single row it detects no orbit
with more blocks than colors.
-/

@[expose] public section
noncomputable section
namespace CatLib.PartitionDiagram
open CategoryTheory Idempotents Limits
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

/-- EGNO 9.12.4. The additive and idempotent completion of the partition category. -/
abbrev DeligneRep {k : Type*} [Field k] (t : k) := Karoubi (Mat_ (Row t))

/-- The canonical embedding of tensor powers. -/
def rows {k : Type*} [Field k] (t : k) : Row t ⥤ DeligneRep t :=
  Mat_.embedding _ ⋙ toKaroubi _

variable (k : Type) [Field k] (n : ℕ)

local instance representationsSplit : IsIdempotentComplete (FDRep k (Equiv.Perm (Fin n))) := by
  rw [isIdempotentComplete_iff_hasEqualizer_of_id_and_idempotent]
  intros
  infer_instance

/-- EGNO 9.12.5(iii), the additive interpolation functor to `Rep(Sₙ)`. -/
def interpolate : DeligneRep (n:k) ⥤ FDRep k (Equiv.Perm (Fin n)) :=
  AdditiveEnvelope.complete (specialize k n)

instance interpolate_additive : (interpolate k n).Additive := by
  unfold interpolate
  infer_instance

instance interpolate_full : (interpolate k n).Full := by
  unfold interpolate
  infer_instance

/-- EGNO 9.12.6. The orbit with all vertices distinctly colored already
gives a nonzero morphism in the kernel on a row of length `n + 1`. -/
theorem interpolate_not_faithful : ¬ (interpolate k n).Faithful := by
  intro h
  let : (AdditiveEnvelope.complete (specialize k n)).Faithful := h
  exact specialize_not_faithful k n (AdditiveEnvelope.faithful_of_complete _)

end CatLib.PartitionDiagram
