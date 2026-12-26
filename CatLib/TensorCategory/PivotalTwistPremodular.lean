/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The twist of a spherical structure on a braided fusion category with split simple objects.
-/
public import CatLib.TensorCategory.PivotalTwistBalanced.Properties
public import CatLib.TensorCategory.PivotalTwistTrace
public import CatLib.TensorCategory.Modular.Properties

@[expose] public section
open CatLib
/-!
# A braided spherical fusion category with split simple objects is pre-modular

Müger states his modularity criterion twice: for a pre-modular category, a braided fusion
category with a ribbon structure, and for a braided fusion category with a spherical
structure. The passage from the second setting to the first is the subject of this file.

Let `C` be a braided semisimple tensor category over a field `F` with a spherical structure,
in which every endomorphism of a simple object is a scalar. No hypothesis is made on the field.
The spherical structure determines the automorphism `CatLib.TensorCategory.pivotalTwist C` of the identity
functor, which satisfies the balancing axiom in every braided pivotal category
(`CatLib.TensorCategory.isTwist_pivotalTwist`) and is compatible with duality because the left and the
right traces agree (`CatLib.TensorCategory.isRibbon_pivotalTwist_of_isTwist`).

* `CatLib.TensorCategory.isRibbon_pivotalTwist_of_surjective_algebraMap`: the twist of the spherical
  structure is a ribbon structure. Finiteness is not needed here.
* `CatLib.TensorCategory.isPremodular_pivotalTwist_of_surjective_algebraMap`: if `C` is moreover a fusion
  category, it is pre-modular for this twist.

Both are stated with the structure maps `F → End X` of the simple objects, of which only the
surjectivity is needed: this is the form in which the hypothesis on the simple objects appears
in the statements on modularity.
-/

open CategoryTheory MonoidalCategory
open CatLib.ChosenPivotal (pivotalIso pivotalIso_naturality)

universe w v u

namespace CatLib.TensorCategory

variable (F : Type w) [Field F] {C : Type u} [Category.{v} C] [Preadditive C] [Linear F C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [PivotalStructure C]
  [TraceSpherical C]

/-- **The twist of a spherical structure is a ribbon structure.** Let `C` be a braided
semisimple tensor category over a field `F` with a spherical structure, and suppose that the
structure map `F → End X` is surjective for every simple object `X`. Then the twist of the
spherical structure is a ribbon structure: it satisfies the balancing axiom and is compatible
with duality. -/
theorem isRibbon_pivotalTwist_of_surjective_algebraMap [AdmitsTensor F C] [HasSimpleBiproducts C]
    (hsplit : ∀ X : C, Simple X → Function.Surjective (algebraMap F (End X))) :
    IsRibbon (pivotalTwist C pivotalIso pivotalIso_naturality) :=
  isRibbon_pivotalTwist_of_isTwist F (isTwist_pivotalTwist C) fun X hX =>
    exists_eq_smul_id_of_surjective_algebraMap (hsplit X hX)

/-- **A braided spherical fusion category with split simple objects is pre-modular.** Let `C`
be a braided fusion category over a field `F` with a spherical structure, and suppose that the
structure map `F → End X` is surjective for every simple object `X`. Then `C` is pre-modular
for the twist of the spherical structure. -/
theorem isPremodular_pivotalTwist_of_surjective_algebraMap [AdmitsFusion F C]
    (hsplit : ∀ X : C, Simple X → Function.Surjective (algebraMap F (End X))) :
    IsPremodular F (pivotalTwist C pivotalIso pivotalIso_naturality) :=
  haveI := AdmitsMultifusion.toHasSimpleBiproducts F (C := C)
  ⟨inferInstance, isRibbon_pivotalTwist_of_surjective_algebraMap F hsplit⟩

end CatLib.TensorCategory
