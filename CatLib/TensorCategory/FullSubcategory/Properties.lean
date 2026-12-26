/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.TensorCat.FullSubcategory.
-/
module
/-
Duals, pivotal structures and traces in full monoidal subcategories.
-/
public import CatLib.TensorCategory.FullSubcategory

@[expose] public section
open CatLib
/-! # Rigid and pivotal structures on full monoidal subcategories -/

universe v u

namespace CategoryTheory

open MonoidalCategory

namespace ObjectProperty

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (P : ObjectProperty C) [P.IsMonoidal]

section RightRigid

variable [RightRigidCategory C] (h : ∀ X : C, P X → P (Xᘁ))

/-- A full monoidal subcategory of a right rigid category that contains the right dual of
each of its objects is right rigid, with the duals, coevaluations and evaluations of the
ambient category. -/
@[instance_reducible]
def rightRigidFullSubcategory : RightRigidCategory P.FullSubcategory where
  rightDual X :=
    { rightDual := ⟨(X.obj)ᘁ, h X.obj X.property⟩
      exact := P.exactPairingFullSubcategory X ⟨(X.obj)ᘁ, h X.obj X.property⟩ }

end RightRigid

section Pivotal

variable [RightRigidCategory C] [PivotalStructure C] (h : ∀ X : C, P X → P (Xᘁ))

end Pivotal

end ObjectProperty

end CategoryTheory
