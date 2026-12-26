/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Lemmas.TensorCat.SimpleClassDual

@[expose] public section
/-! # Symmetries of the fusion multiplicities -/

open CategoryTheory CategoryTheory.Limits Module MonoidalCategory

universe w v u

namespace TensorCat

section FusionRules

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsMultitensor k C] [IsSemisimple C]

omit [IsAlgClosed k] [IsMultitensor k C] [IsSemisimple C] in
/-- Fusion multiplicities only depend on the isomorphism classes of the three objects. -/
theorem fusionCoeff_congr {X X' Y Y' Z Z' : C} (eX : X ≅ X') (eY : Y ≅ Y') (eZ : Z ≅ Z') :
    fusionCoeff k X Y Z = fusionCoeff k X' Y' Z' :=
  (Linear.homCongr k eZ (eX ⊗ᵢ eY)).finrank_eq

end FusionRules

section Labels

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C]

omit [IsAlgClosed k] in
/-- The chosen representative of the unit class of a fusion category is isomorphic to the unit
object. -/
theorem SimpleClass.nonempty_unit_out_iso [IsFusion k C] :
    Nonempty ((SimpleClass.unit k C).out ≅ 𝟙_ C) :=
  have := IsFusion.simple_unit k C
  SimpleClass.nonempty_out_mk_iso (𝟙_ C)

omit [IsAlgClosed k] in
/-- The chosen representative of the dual class of a class of simple objects is isomorphic to
any right dual of the chosen representative of the class. -/
theorem SimpleClass.nonempty_dual_out_iso [IsMultifusion k C] (a : SimpleClass C) (Y : C)
    [ExactPairing a.out Y] : Nonempty ((SimpleClass.dual k a).out ≅ Y) := by
  have := IsMultitensor.simple_of_exactPairing k a.out Y
  have h : SimpleClass.dual k a = SimpleClass.mk Y := by
    conv_lhs => rw [← SimpleClass.mk_out a]
    exact SimpleClass.dual_mk k a.out Y
  rw [h]
  exact SimpleClass.nonempty_out_mk_iso Y

end Labels

end TensorCat
