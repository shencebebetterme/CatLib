/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from Canon.Lemmas.TensorCat.SimpleClassDual.
-/
module
/-
The unit class and the dual class among the isomorphism classes of simple objects.
-/
public import Canon.Lemmas.TensorCat.SimpleClass.Additional
public import Canon.Lemmas.TensorCat.SimpleClassDual

@[expose] public section
/-! # Unit and dual classes of simple objects -/

namespace TensorCat

namespace SimpleClass

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- In a multifusion category, the chosen representative of every class of simple objects
has a left dual which is the chosen representative of a class. -/
theorem exists_exactPairing_out_left [IsMultifusion k C] (a : SimpleClass C) :
    ∃ b : SimpleClass C, Nonempty (ExactPairing b.out a.out) := by
  obtain ⟨Y, ⟨p⟩⟩ := IsMultitensor.exists_leftDual k a.out
  have := IsMultitensor.simple_of_exactPairing_right k Y a.out
  obtain ⟨e⟩ := nonempty_out_mk_iso Y
  exact ⟨mk Y, ⟨exactPairingCongrLeft e⟩⟩

/-- A class whose chosen representative is a right dual of the chosen representative of `a`
is the dual class of `a`. -/
theorem dual_eq_of_exactPairing_out [IsMultifusion k C] (a b : SimpleClass C)
    (h : Nonempty (ExactPairing a.out b.out)) : dual k a = b := by
  obtain ⟨p⟩ := h
  have := dual_mk k a.out b.out
  rwa [mk_out, mk_out] at this

end SimpleClass

end TensorCat
