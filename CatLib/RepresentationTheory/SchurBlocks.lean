/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 19:23:00 +08:00
-/
module

public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.Data.Matrix.Basic

/-! # Multiplicity matrices of intertwiners -/

@[expose] public section

namespace CatLib.RepresentationTheory

open Representation

variable {k G ι : Type*} [Field k] [Monoid G]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (ρ : ∀ i, Representation k G (V i))

/-- Restrict an endomorphism to one summand, then project onto another. -/
noncomputable def intertwiningBlock [DecidableEq ι]
    (f : IntertwiningMap (directSum ρ) (directSum ρ)) (i j : ι) :
    IntertwiningMap (ρ j) (ρ i) where
  toLinearMap := DirectSum.component k ι V i ∘ₗ f.toLinearMap ∘ₗ DirectSum.lof k ι V j
  isIntertwining' g := by
    ext v
    change f (DirectSum.lof k ι V j (ρ j g v)) i = ρ i g (f (DirectSum.lof k ι V j v) i)
    have h := IntertwiningMap.isIntertwining (directSum ρ) (directSum ρ) f g (DirectSum.lof k ι V j v)
    rw [directSum_apply, DirectSum.lmap_lof] at h
    exact congrArg (fun x => x i) h

/-- Schur's lemma with multiplicities. Index the copies of the irreducible
`ρ i` by `α i`. In these coordinates, every endomorphism has zero entries
between distinct types and a unique scalar matrix times the identity within
each type. Taking a singleton for each `α i` gives scalar diagonal blocks. -/
theorem schur_blocks [IsAlgClosed k] [∀ i, FiniteDimensional k (V i)]
    [∀ i, (ρ i).IsIrreducible]
    (hdist : ∀ i j, i ≠ j → IsEmpty (Representation.Equiv (ρ i) (ρ j)))
    (α : ι → Type*) [DecidableEq (Σ i, α i)]
    (f : IntertwiningMap (directSum (fun p : Σ i, α i => ρ p.1))
      (directSum (fun p : Σ i, α i => ρ p.1))) :
    (∀ i j, i ≠ j → ∀ (a : α i) (b : α j),
      (intertwiningBlock (fun p : Σ i, α i => ρ p.1) f ⟨i, a⟩ ⟨j, b⟩).toLinearMap = 0) ∧
    ∃! A : ∀ i, Matrix (α i) (α i) k, ∀ i (a b : α i),
      (intertwiningBlock (fun p : Σ i, α i => ρ p.1) f ⟨i, a⟩ ⟨i, b⟩).toLinearMap =
        A i a b • LinearMap.id := by
  let B := intertwiningBlock (fun p : Σ i, α i => ρ p.1) f
  constructor
  · intro i j hij a b
    let := hdist j i hij.symm
    have h : (B ⟨i, a⟩ ⟨j, b⟩ : IntertwiningMap (ρ j) (ρ i)) = 0 :=
      Subsingleton.elim _ _
    exact congrArg IntertwiningMap.toLinearMap h
  · have h (i : ι) (a b : α i) := IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed.2
        (B ⟨i, a⟩ ⟨i, b⟩ : IntertwiningMap (ρ i) (ρ i))
    choose A hA using h
    refine ⟨fun i => Matrix.of (A i), fun i a b => ?_, ?_⟩
    · exact congrArg IntertwiningMap.toLinearMap (hA i a b).symm
    · intro C hC
      funext i
      apply Matrix.ext
      intro a b
      apply (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := ρ i)).1
      change _ = algebraMap k (IntertwiningMap (ρ i) (ρ i)) (A i a b)
      rw [hA]
      exact IntertwiningMap.ext (hC i a b).symm

end CatLib.RepresentationTheory
