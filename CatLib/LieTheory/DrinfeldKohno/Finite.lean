/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:52:16 +08:00
-/
module

public import CatLib.LieTheory.DrinfeldKohno.Enveloping
public import Mathlib.Data.Set.Finite.List

/-! # Finite generation in each degree of infinitesimal braids -/

@[expose] public section

/-- There are only finitely many fully bracketed words of given length in a finite alphabet. -/
theorem FreeMagma.finite_length_eq (X : Type*) [Finite X] (d : ℕ) :
    {m : FreeMagma X | m.length = d}.Finite := by
  suffices h : ∀ k : ℕ, {m : FreeMagma X | m.length ≤ k}.Finite from
    (h d).subset fun m (hm : m.length = d) => hm.le
  intro k
  induction k with
  | zero =>
    exact Set.finite_empty.subset fun m hm => absurd hm (FreeMagma.length_pos m).not_ge
  | succ k ih =>
    refine ((Set.finite_range (FreeMagma.of : X → FreeMagma X)).union
      ((ih.prod ih).image fun p => p.1 * p.2)).subset ?_
    intro m
    induction m with
    | ih1 x => exact fun _ => Or.inl ⟨x, rfl⟩
    | ih2 a b _ _ =>
      intro h
      change a.length + b.length ≤ k + 1 at h
      have ha := FreeMagma.length_pos a
      have hb := FreeMagma.length_pos b
      exact Or.inr ⟨(a, b), ⟨show a.length ≤ k by omega, show b.length ≤ k by omega⟩, rfl⟩

instance FreeLieAlgebra.gradedPart_finite (R X : Type*) [CommRing R] [Finite X] (d : ℕ) :
    Module.Finite R (FreeLieAlgebra.gradedPart R X d) :=
  Module.Finite.span_of_finite R ((FreeMagma.finite_length_eq X d).image _)

namespace CatLib

instance ChordDiagram.HorizontalAlgebra.gradedPart_finite (R : Type*) [CommRing R] (n d : ℕ) :
    Module.Finite R (ChordDiagram.HorizontalAlgebra.gradedPart R n d) :=
  Module.Finite.span_of_finite R ((List.finite_length_eq (ChordDiagram.Chord n) d).image _)

/-- All homogeneous parts are finitely generated, even over a commutative base ring. -/
instance LieTheory.DrinfeldKohno.gradedPart_finite (R : Type*) [CommRing R] (n d : ℕ) :
    Module.Finite R (LieTheory.DrinfeldKohno.gradedPart R n d) := by
  unfold LieTheory.DrinfeldKohno.gradedPart
  infer_instance

end CatLib
