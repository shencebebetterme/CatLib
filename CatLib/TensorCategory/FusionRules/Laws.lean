/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.SimpleClassInvolution

@[expose] public section
open CatLib
/-! # Symmetries of the fusion multiplicities -/

open CategoryTheory CategoryTheory.Limits Module MonoidalCategory

universe w v u

namespace CatLib.TensorCategory

section FusionRules

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [AdmitsMultitensor k C] [HasSimpleBiproducts C]

omit [IsAlgClosed k] [AdmitsMultitensor k C] [HasSimpleBiproducts C] in
/-- Fusion multiplicities only depend on the isomorphism classes of the three objects. -/
theorem fusionCoeff_congr {X X' Y Y' Z Z' : C} (eX : X ≅ X') (eY : Y ≅ Y') (eZ : Z ≅ Z') :
    fusionMultiplicity k X Y Z = fusionMultiplicity k X' Y' Z' :=
  (Linear.homCongr k eZ (eX ⊗ᵢ eY)).finrank_eq

end FusionRules

section Labels

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C]

omit [IsAlgClosed k] in
/-- The chosen representative of the unit class of a fusion category is isomorphic to the unit
object. -/
theorem _root_.CatLib.SimpleClass.nonempty_unit_out_iso [AdmitsFusion k C] :
    Nonempty ((SimpleClass.unit C k).rep ≅ 𝟙_ C) :=
  have := AdmitsTensor.simple_unit k C
  SimpleClass.rep_iso (𝟙_ C)

omit [IsAlgClosed k] in
/-- The chosen representative of the dual class of a class of simple objects is isomorphic to
any right dual of the chosen representative of the class. -/
theorem _root_.CatLib.SimpleClass.nonempty_dual_out_iso [AdmitsMultifusion k C] (a : SimpleClass C) (Y : C)
    [ExactPairing a.rep Y] : Nonempty ((SimpleClass.dual k a).rep ≅ Y) := by
  have := AdmitsMultitensor.simple_of_exactPairing k a.rep Y
  have h : SimpleClass.dual k a = SimpleClass.of Y := by
    conv_lhs => rw [← SimpleClass.of_rep a]
    exact SimpleClass.dual_of k a.rep Y
  rw [h]
  exact SimpleClass.rep_iso Y

end Labels

end CatLib.TensorCategory
