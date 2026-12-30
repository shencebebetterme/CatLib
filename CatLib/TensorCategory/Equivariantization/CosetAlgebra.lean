/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:37:53 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.MapAugmentation
public import CatLib.TensorCategory.Equivariantization.RepRestriction
public import CatLib.Models.FiniteGroupRepresentations.CosetCondensation

/-! # Coset algebras in an equivariantization

Functions on `G/H` yield a transparent connected étale algebra in `Cᴳ`.
The identity coset is fixed by `H`, so its evaluation gives an augmentation
after restriction to `Cᴴ`.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory MonoidalCategory CategoricalGroupAction Limits
open scoped SubgroupAction
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

universe u
variable (k : Type u) [Field k] {G : Type u} [Group G] [Finite G]
    (H : Subgroup G) (C : Type*) [Category* C] [TensorCategory k C]
    [CategoricalGroupAction G C] [TensorGroupAction k G C]

local notation "R" => FiniteGroupRepresentations.restrict k H
local notation "A" => FiniteGroupRepresentations.cosetAlgebra k G H
local instance : (R).Monoidal := FiniteGroupRepresentations.restrictMonoidal k H

/-- The algebra of functions on `G/H` in the canonical representation subcategory. -/
abbrev cosetAlgebra : Mon (EquivariantObject G C) :=
  (repInclusion k G C).mapMon.obj (A)

/-- Evaluation at the identity coset, transported through the restriction square. -/
def cosetCharacter :
    (restrict H C).mapMon.obj (cosetAlgebra k H C) ⟶ Mon.trivial (EquivariantObject H C) :=
  mapAugmentation (repRestriction k H C).hom (A)
    (FiniteGroupRepresentations.cosetCharacter k H)

variable [BraidedCategory C] [IsBraidedGroupAction G C]

/-- The coset algebra is connected and étale in arbitrary characteristic. -/
theorem cosetAlgebra_etale : IsConnectedEtaleAlgebraObject k (cosetAlgebra k H C).X :=
  (FiniteGroupRepresentations.cosetAlgebra_etale k G H).map
    (repInclusion k G C) (repFullyFaithful k G C)

instance cosetAlgebra_comm : IsCommMonObj (cosetAlgebra k H C).X :=
  (cosetAlgebra_etale k H C).1.1

/-- Every equivariant object centralizes the coset algebra. -/
theorem cosetAlgebra_transparent (X : EquivariantObject G C) :
    Centralizes X (cosetAlgebra k H C).X :=
  rep_transparent k G C (A).X X

end CatLib.EquivariantObject
