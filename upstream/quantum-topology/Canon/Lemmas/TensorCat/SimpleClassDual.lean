/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The unit class and the dual class among the isomorphism classes of simple objects.
-/
public import Canon.Lemmas.TensorCat.LeftRightDual
public import Canon.Lemmas.TensorCat.SimpleClass

@[expose] public section
/-! # Unit and dual classes of simple objects -/

namespace TensorCat

namespace SimpleClass

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

/-- Every class is the class of a simple object. -/
theorem exists_rep {C : Type u} [Category.{v} C] [HasZeroMorphisms C] (a : SimpleClass C) :
    ∃ (X : C) (h : Simple X), a = @mk C _ _ X h :=
  ⟨a.out, inferInstance, (Quotient.out_eq a).symm⟩

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- In a multifusion category, the chosen representative of every class of simple objects
has a right dual which is the chosen representative of a class. -/
theorem exists_exactPairing_out [IsMultifusion k C] (a : SimpleClass C) :
    ∃ b : SimpleClass C, Nonempty (ExactPairing a.out b.out) := by
  obtain ⟨Y, ⟨p⟩⟩ := IsMultitensor.exists_rightDual k a.out
  have := IsMultitensor.simple_of_exactPairing k a.out Y
  obtain ⟨e⟩ := nonempty_out_mk_iso Y
  exact ⟨mk Y, ⟨exactPairingCongrRight e⟩⟩

/-- The chosen representative of the dual class is a right dual of the chosen
representative of the class. -/
theorem nonempty_exactPairing_out_dual [IsMultifusion k C] (a : SimpleClass C) :
    Nonempty (ExactPairing a.out (dual k a).out) := by
  have h := exists_exactPairing_out k a
  rw [dual, dite_eq_left h]
  exact h.choose_spec

/-- The dual class of the class of `X` is the class of any right dual `Y` of `X`. -/
theorem dual_mk [IsMultifusion k C] (X Y : C) [Simple X] [Simple Y] [p : ExactPairing X Y] :
    dual k (mk X) = mk Y := by
  obtain ⟨q⟩ := nonempty_exactPairing_out_dual k (mk X)
  obtain ⟨e⟩ := nonempty_out_mk_iso X
  have q' : ExactPairing (mk X).out Y := exactPairingCongrLeft e
  rw [← mk_out (dual k (mk X))]
  exact (mk_eq_mk_iff _ _).mpr ⟨rightDualIso q q'⟩

/-- The dual class of the class of `X` is also the class of any left dual `Y` of `X`: in a
multifusion category the two duals of a simple object are isomorphic. -/
theorem dual_mk_of_leftDual [IsMultifusion k C] (X Y : C) [Simple X] [Simple Y]
    [ExactPairing Y X] : dual k (mk X) = mk Y := by
  obtain ⟨Y', ⟨p⟩⟩ := IsMultitensor.exists_rightDual k X
  have := IsMultitensor.simple_of_exactPairing k X Y'
  rw [dual_mk k X Y']
  exact (mk_eq_mk_iff _ _).mpr (IsMultifusion.nonempty_iso_of_exactPairing k X Y' Y)

/-- The dual class of the dual class of a class is the class itself. -/
theorem dual_dual [IsMultifusion k C] (a : SimpleClass C) : dual k (dual k a) = a := by
  obtain ⟨p⟩ := nonempty_exactPairing_out_dual k a
  have h := dual_mk_of_leftDual k (dual k a).out a.out
  rwa [mk_out, mk_out] at h

/-- Passing to the dual class is an involution of the classes of simple objects of a
multifusion category. -/
theorem dual_involutive [IsMultifusion k C] :
    Function.Involutive (dual k : SimpleClass C → SimpleClass C) :=
  dual_dual k

/-- The class of the unit object of a fusion category is its own dual. -/
theorem dual_unit [IsFusion k C] : dual k (unit k C) = unit k C :=
  have := IsFusion.simple_unit k C
  dual_mk k (𝟙_ C) (𝟙_ C)

end SimpleClass

end TensorCat
