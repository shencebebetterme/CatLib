/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The unit class and the dual class among the isomorphism classes of simple objects.
-/
public import CatLib.TensorCategory.SimpleClassDuality
public import CatLib.TensorCategory.LeftRightDual

@[expose] public section
open CatLib
/-! # Unit and dual classes of simple objects -/

namespace CatLib.SimpleClass

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- The dual class of the class of `X` is also the class of any left dual `Y` of `X`: in a
multifusion category the two duals of a simple object are isomorphic. -/
theorem dual_mk_of_leftDual [AdmitsMultifusion k C] (X Y : C) [Simple X] [Simple Y]
    [ExactPairing Y X] : dual k (of X) = of Y := by
  obtain ⟨Y', ⟨p⟩⟩ := AdmitsMultitensor.exists_rightDual k X
  have := AdmitsMultitensor.simple_of_exactPairing k X Y'
  rw [dual_of k X Y']
  exact (of_eq_iff).mpr (AdmitsMultifusion.nonempty_iso_of_exactPairing k X Y' Y)

/-- The dual class of the dual class of a class is the class itself. -/
theorem dual_dual [AdmitsMultifusion k C] (a : SimpleClass C) : dual k (dual k a) = a := by
  obtain ⟨p⟩ := exactPairing_dual k a
  have h := dual_mk_of_leftDual k (dual k a).rep a.rep
  rwa [of_rep, of_rep] at h

/-- Passing to the dual class is an involution of the classes of simple objects of a
multifusion category. -/
theorem dual_involutive [AdmitsMultifusion k C] :
    Function.Involutive (dual k : SimpleClass C → SimpleClass C) :=
  dual_dual k

/-- The class of the unit object of a fusion category is its own dual. -/
theorem dual_unit [AdmitsFusion k C] : dual k (unit C k) = unit C k :=
  have := AdmitsTensor.simple_unit k C
  dual_of k (𝟙_ C) (𝟙_ C)

end CatLib.SimpleClass
