/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Modular subcategories of a braided category with a twist.
-/
public import CatLib.TensorCategory.FullSubcategory.Properties
public import CatLib.TensorCategory.Modular.Properties
public import CatLib.TensorCategory.RestrictTwist
public import CatLib.TensorCategory.ThickMonoidal

@[expose] public section
/-!
# Modular subcategories

A full subcategory of a braided `k`-linear monoidal category `C` with duals and a twist `θ` is
given by the property `P : ObjectProperty C` of its objects.  It is a modular subcategory when
`P` holds of the unit object, is preserved by tensor products, direct sums of two objects,
retracts and duals, and the full subcategory on `P` is a modular category for the tensor
product, the braiding and the duals of `C` and the restriction `CatLib.TensorCategory.restrictTwist P θ`
of the twist.  The ambient category is not required to be modular.

## Main definitions

* `CatLib.TensorCategory.IsModularSubcategory k θ P`: `P` is a modular subcategory.
-/

universe w v u

namespace CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- A class `P` of objects of a braided `k`-linear monoidal category `C` with duals and an
automorphism `θ` of the identity functor is a modular subcategory when it contains the unit
object and the tensor product of any two of its objects, every retract of one of its objects,
every direct sum of two of its objects and the dual of each of its objects, and the full
subcategory on `P`, with the tensor product, the braiding and the duals of `C` and the
restriction of `θ`, is a modular category over `k`.

Convention: the ambient category need not be modular; a subobject is read as a retract (the same thing in a semisimple category), and a direct sum of two objects as the point of a binary bicone that is a bilimit.

See more: muger-structure-modular-categories p.10
See more: muger-structure-modular-categories p.4
See more: rowell-wang-math-tqc p.40 -/
def IsModularSubcategory (θ : 𝟭 C ≅ 𝟭 C) (P : ObjectProperty C) : Prop :=
  ∃ (_ : IsThickMonoidal P) (h : ∀ X : C, P X → P Xᘁ),
    letI := P.rightRigidFullSubcategory h
    IsModular k (restrictTwist P θ)

/-- With the closure conditions supplied, modularity is precisely
modularity of the restricted twist. -/
theorem isModularSubcategory_iff_restrictTwist (θ : 𝟭 C ≅ 𝟭 C)
    (P : ObjectProperty C) [IsThickMonoidal P] (h : ∀ X : C, P X → P Xᘁ) :
    IsModularSubcategory k θ P ↔
      letI := P.rightRigidFullSubcategory h
      IsModular k (restrictTwist P θ) :=
  ⟨fun ⟨_, _, hm⟩ => hm, fun hm => ⟨inferInstance, h, hm⟩⟩

end CatLib.TensorCategory
