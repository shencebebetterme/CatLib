/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:05:45 +08:00
-/
module

public import CatLib.FusionCategory.DescentInStages
public import CatLib.FusionCategory.RelativeProjection
public import CatLib.Models.FiniteGroupRepresentations.CosetTower

/-! # Monoidal transitivity of coset condensation

For an arbitrary subgroup chain, restriction to the smaller subgroup
factors through restriction to the larger one. This comparison lifts
through the two condensations. The natural isomorphism is monoidal
and is defined on all local modules, without choices of coset representatives.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteGroupRepresentations
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
universe u

variable (k : Type u) [Field k] {G : Type u} [Group G] {H K : Subgroup G} (h : H ≤ K)

attribute [local instance] precomposeBraided restrict_additive restrict_linear

local notation "T" => braidedRestriction k (MulEquiv.symm (Subgroup.subgroupOfEquivOfLe h))
local notation "J" => Subgroup.subgroupOf H K

/-- The restriction to a subgroup factors through every intermediate
subgroup. The comparison on underlying vector spaces is the identity. -/
def restrictInStages :
    restrict k H ≅ restrict k K ⋙ restrict k (J) ⋙ (T).equiv.functor :=
  Iso.refl _

instance restrictInStages_monoidal :
    (restrictInStages k h).hom.IsMonoidal := by
  constructor
  · apply Action.hom_ext
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  · intro X Y
    apply Action.hom_ext
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x y
    rfl

variable [Finite G]

theorem cosetCharacter_fiber :
    (restrictInStages k h).hom.app (cosetAlgebra k G H).X ≫
      (T).equiv.functor.map ((restrict k (J)).map (cosetFiberMap k H K).hom ≫
        (cosetCharacter k (J)).hom) = (cosetCharacter k H).hom ≫ ε (T).equiv.functor := by
  apply Action.hom_ext
  apply InducedCategory.hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

variable [IsAlgClosed k] [NeZero (Nat.card G : k)]
attribute [local instance] subgroup_nonzero

/-- The quotient map from the restricted representation to the fiber
at the identity coset. -/
def cosetQuotient (H : Subgroup G) :
    LocalModules.forget (cosetAlgebra k G H).X ⋙ restrict k H ⟶
      (cosetCondensation k H).equiv.functor :=
  LocalModules.augmentedProjection (restrict k H) (coset_transparent k H)
    (cosetAlgebra_etale k G H) (restrict_dominant k H) (cosetCharacter k H)
    (coset_dimension k H)

instance cosetQuotient_monoidal (H : Subgroup G) :
    (cosetQuotient k H).IsMonoidal :=
  LocalModules.augmentedProjection_monoidal (restrict k H) (coset_transparent k H)
    (cosetAlgebra_etale k G H) (restrict_dominant k H) (cosetCharacter k H)
    (coset_dimension k H)

theorem cosetQuotient_fiber :
    (cosetQuotient k K).app (LocalModules.fromExtension (cosetExtension k h).hom).X ≫
      (cosetRelativeIso k h).hom.hom = (cosetFiberMap k H K).hom :=
  LocalModules.augmentedProjection_relativeAlgebraMap (restrict k K) (coset_transparent k K)
    (cosetAlgebra_etale k G K) (restrict_dominant k K) (cosetCharacter k K)
    (coset_dimension k K) (cosetExtension k h).hom (cosetFiberMap k H K)
    (cosetExtension_fiber k h)

end CatLib.FiniteGroupRepresentations
