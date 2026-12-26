/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 02:32:47 +08:00
-/
/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Mathlib.CategoryTheory.Simple

public import CatLib.CategoryTheory.Linear.EndScalar
public import CatLib.TensorCategory.Pivotal.Structure

/-! # Squared norms from right duals

The two loops of a double-dual comparison make sense without choosing a
pivot. Read them as scalars using the same operation for both loops.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory

variable (k : Type*) [Field k] {D : Type*} [Category* D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] [RightRigidCategory D]

/-- The product of the two traces in EGNO (7.70). For a simple object of a fusion
category over an algebraically closed field the product is independent of `e`. -/
def squaredNormOfIso {X : D} (e : X ≅ (doubleDual D).obj X) : k :=
  endScalar k (leftQuantumTrace e.hom).asHom * endScalar k (inverseQuantumTrace e.inv)

omit [Preadditive D] in
/-- Closing the inverse on the other side agrees with the trace of its mate. -/
theorem inverseQuantumTrace_eq_mate {X : D} (f : (doubleDual D).obj X ⟶ X) :
    inverseQuantumTrace f = (leftQuantumTrace (rightAdjointMate f)).asHom := by
  exact congrArg (fun g => η_ (Xᘁ : D) ((Xᘁ : D)ᘁ) ≫ g)
    (rightAdjointMate_comp_evaluation f).symm

/-- The second loop can also be evaluated on the right mate of the inverse. -/
theorem squaredNormOfIso_eq_traces {X : D} (e : X ≅ (doubleDual D).obj X) :
    squaredNormOfIso k e = endScalar k (leftQuantumTrace e.hom).asHom *
      endScalar k (leftQuantumTrace (rightAdjointMate e.inv)).asHom := by
  rw [squaredNormOfIso, inverseQuantumTrace_eq_mate]

open Classical in
/-- The common squared norm of a simple object when the comparisons exist and
give a unique scalar. As for `endScalar`, the value defaults to zero otherwise. -/
def squaredNorm (X : D) [Simple X] : k :=
  if h : ∃ c : k, Set.range (fun e : X ≅ (doubleDual D).obj X => squaredNormOfIso k e) = {c} then
    h.choose
  else 0

/-- Compute the common value at any comparison once independence is known. -/
theorem squaredNorm_eq_of_forall {X : D} [Simple X] (e : X ≅ (doubleDual D).obj X)
    (h : ∀ a : X ≅ (doubleDual D).obj X, squaredNormOfIso k a = squaredNormOfIso k e) :
    squaredNorm k X = squaredNormOfIso k e := by
  have : Nonempty (X ≅ (doubleDual D).obj X) := ⟨e⟩
  have hex : ∃ c : k, Set.range (fun a : X ≅ (doubleDual D).obj X => squaredNormOfIso k a) = {c} :=
    ⟨_, Set.range_eq_singleton_iff.mpr h⟩
  rw [squaredNorm, dite_eq_left hex]
  exact (Set.range_eq_singleton_iff.mp hex.choose_spec e).symm

end CatLib
