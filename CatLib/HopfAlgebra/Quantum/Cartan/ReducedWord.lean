/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology cc485809, R1537, Lean 4.35.
-/
module

public import CatLib.HopfAlgebra.Quantum.Cartan.Word
public import Mathlib.Data.Finsupp.SMul
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
set_option maxHeartbeats 800000
namespace CatLib

/-!
# Lemmas on reduced words of a Cartan datum

Computation rules for the simple reflections of the root lattice, the involutivity of the
reflections, the behaviour of word products under concatenation, and the closure properties of
reduced words that the examples and tests use.

-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} (C : CartanDatum I)

/-- The coroot pairing of a multiple of a simple root: `⟨n α_j, α_i^∨⟩ = n * a i j`. -/
@[simp]
theorem simpleCoroot_single (i j : I) (n : ℤ) :
    C.simpleCoroot i (Finsupp.single j n) = n * C.A i j := by
  simp [simpleCoroot]

/-- The defining formula of the simple reflection: `s_i μ = μ - ⟨μ, α_i^∨⟩ α_i`. -/
theorem rootLatticeReflection_apply (i : I) (μ : I →₀ ℤ) :
    C.rootLatticeReflection i μ = μ - Finsupp.single i (C.simpleCoroot i μ) := by
  simp [rootLatticeReflection]

/-- The simple reflection on a multiple of a simple root: `s_i (n α_j) = n α_j - n a i j α_i`. -/
theorem rootLatticeReflection_single (i j : I) (n : ℤ) :
    C.rootLatticeReflection i (Finsupp.single j n) =
      Finsupp.single j n - Finsupp.single i (n * C.A i j) := by
  rw [rootLatticeReflection_apply, simpleCoroot_single]

/-- A simple reflection negates its own simple root. -/
theorem rootLatticeReflection_single_self (i : I) (n : ℤ) :
    C.rootLatticeReflection i (Finsupp.single i n) = Finsupp.single i (-n) := by
  rw [rootLatticeReflection_single, C.diag, ← Finsupp.single_sub]
  congr 1
  ring

/-- The coroot pairing changes sign under its own reflection: `⟨s_i μ, α_i^∨⟩ = -⟨μ, α_i^∨⟩`. -/
theorem simpleCoroot_rootLatticeReflection_self (i : I) (μ : I →₀ ℤ) :
    C.simpleCoroot i (C.rootLatticeReflection i μ) = -C.simpleCoroot i μ := by
  rw [rootLatticeReflection_apply, map_sub, simpleCoroot_single, C.diag]
  ring

/-- Simple reflections are involutions. -/
theorem rootLatticeReflection_rootLatticeReflection (i : I) (μ : I →₀ ℤ) :
    C.rootLatticeReflection i (C.rootLatticeReflection i μ) = μ := by
  rw [rootLatticeReflection_apply, simpleCoroot_rootLatticeReflection_self, rootLatticeReflection_apply,
    Finsupp.single_neg]
  abel

/-- Simple reflections are involutions, as a composite of additive maps. -/
theorem rootLatticeReflection_comp_self (i : I) :
    (C.rootLatticeReflection i).comp (C.rootLatticeReflection i) = AddMonoidHom.id (I →₀ ℤ) :=
  AddMonoidHom.ext fun μ => C.rootLatticeReflection_rootLatticeReflection i μ

/-- The product of the empty word is the identity. -/
@[simp]
theorem wordProd_nil : C.wordProd [] = AddMonoidHom.id (I →₀ ℤ) :=
  rfl

/-- The product of a word starts with the reflection of its first letter. -/
@[simp]
theorem wordProd_cons (i : I) (w : List I) :
    C.wordProd (i :: w) = (C.rootLatticeReflection i).comp (C.wordProd w) :=
  rfl

/-- The product of a concatenation is the composite of the products. -/
theorem wordProd_append (u w : List I) :
    C.wordProd (u ++ w) = (C.wordProd u).comp (C.wordProd w) := by
  induction u with
  | nil => rfl
  | cons i u ih => rw [List.cons_append, wordProd_cons, ih, wordProd_cons, AddMonoidHom.comp_assoc]

/-- A word with a repeated letter in front has the product of the rest. -/
theorem wordProd_cons_cons_self (i : I) (w : List I) :
    C.wordProd (i :: i :: w) = C.wordProd w := by
  rw [wordProd_cons, wordProd_cons, ← AddMonoidHom.comp_assoc, rootLatticeReflection_comp_self,
    AddMonoidHom.id_comp]

/-- The empty word is reduced. -/
theorem isReducedWord_nil : C.IsReducedWord [] := fun _ _ => Nat.zero_le _

/-- A one-letter word is reduced: a simple reflection is not the identity. -/
theorem isReducedWord_singleton (i : I) : C.IsReducedWord [i] := by
  intro w' h
  rcases w' with _ | ⟨j, w'⟩
  · exfalso
    have h1 := DFunLike.congr_fun h (Finsupp.single i 1)
    simp only [wordProd_nil, AddMonoidHom.id_apply, wordProd_cons, AddMonoidHom.comp_apply,
      rootLatticeReflection_single_self] at h1
    have h2 := DFunLike.congr_fun h1 i
    simp at h2
  · simp

/-- A word with two equal adjacent letters is not reduced. -/
theorem not_isReducedWord_of_adjacent (u : List I) (i : I) (w : List I) :
    ¬ C.IsReducedWord (u ++ i :: i :: w) := by
  intro h
  have key : C.wordProd (u ++ w) = C.wordProd (u ++ i :: i :: w) := by
    rw [wordProd_append, wordProd_append, wordProd_cons_cons_self]
  have := h (u ++ w) key
  simp only [List.length_append, List.length_cons] at this
  omega

/-- Every initial segment of a reduced word is reduced. -/
theorem IsReducedWord.of_append_left {u w : List I} (h : C.IsReducedWord (u ++ w)) :
    C.IsReducedWord u := by
  intro u' hu'
  have key : C.wordProd (u' ++ w) = C.wordProd (u ++ w) := by
    rw [wordProd_append, wordProd_append, hu']
  have := h (u' ++ w) key
  simp only [List.length_append] at this
  omega

/-- Every final segment of a reduced word is reduced. -/
theorem IsReducedWord.of_append_right {u w : List I} (h : C.IsReducedWord (u ++ w)) :
    C.IsReducedWord w := by
  intro w' hw'
  have key : C.wordProd (u ++ w') = C.wordProd (u ++ w) := by
    rw [wordProd_append, wordProd_append, hw']
  have := h (u ++ w') key
  simp only [List.length_append] at this
  omega

/-- A reduced word is a longest reduced word as soon as every word has the same product as some
word that is not longer than it. -/
theorem IsReducedWord.isLongestWord {w : List I} (h : C.IsReducedWord w)
    (hcover : ∀ u : List I, ∃ u' : List I, u'.length ≤ w.length ∧ C.wordProd u' = C.wordProd u) :
    C.IsLongestWord w := by
  refine ⟨h, fun w' hw' => ?_⟩
  obtain ⟨u', hlen, hprod⟩ := hcover w'
  exact (hw' u' hprod).trans hlen

/-- The root attached to the first letter of a word is the simple root of that letter. -/
theorem wordRoot_zero (i : I) (w : List I) :
    C.wordRoot (i :: w) ⟨0, Nat.succ_pos _⟩ = Finsupp.single i 1 := by
  simp [wordRoot]

end CartanDatum
end QuantumGroup

end CatLib
