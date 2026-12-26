/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.TensorCat.SimpleClassDual.
-/
module
/-
The unit class and the dual class among the isomorphism classes of simple objects.
-/
public import CatLib.TensorCategory.SimpleClass.Properties
public import CatLib.TensorCategory.SimpleClassInvolution

@[expose] public section
open CatLib
/-! # Unit and dual classes of simple objects -/

namespace CatLib.SimpleClass

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- A class whose chosen representative is a right dual of the chosen representative of `a`
is the dual class of `a`. -/
theorem dual_eq_of_exactPairing_out [AdmitsMultifusion k C] (a b : SimpleClass C)
    (h : Nonempty (ExactPairing a.rep b.rep)) : dual k a = b := by
  obtain ⟨p⟩ := h
  have := dual_of k a.rep b.rep
  rwa [of_rep, of_rep] at this

end CatLib.SimpleClass
