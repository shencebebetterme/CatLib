/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Nilpotent
public import CatLib.TensorCategory.Rigidity.SimpleDuals
public import Mathlib.Algebra.Group.MinimalAxioms

@[expose] public section
open CatLib
/-! # The adjoint subcategory and the universal grading -/

universe g v u

open CategoryTheory MonoidalCategory Limits

namespace CatLib.FusionCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RigidCategory C] [HasSchurDecomposition C]

namespace TensorSubcategory

/-- An object all whose simple constituents lie in a tensor subcategory lies in it. -/
theorem prop_of_forall_simple (T : TensorSubcategory C) {A : C}
    (h : ∀ (Z : C) [Simple Z], Nonempty (Retract Z A) → T.prop Z) : T.prop A := by
  have := CategoryTheory.Abelian.hasFiniteBiproducts (C := C)
  obtain ⟨n, Z, p, s, hZ, hsp, htot⟩ :=
    (HasSimpleBiproducts.decompose A).exists_total
  refine T.prop.prop_of_retract (⟨biproduct.lift p, biproduct.desc s, by
    rw [biproduct.lift_desc, htot]⟩ : Retract A (⨁ Z)) ?_
  exact T.prop.prop_of_isLimit (biproduct.isLimit Z) fun j =>
    @h _ (hZ j.as) ⟨⟨s j.as, p j.as, hsp j.as⟩⟩

variable [Simple (𝟙_ C)] (S : TensorSubcategory C)

end TensorSubcategory

end CatLib.FusionCategory
