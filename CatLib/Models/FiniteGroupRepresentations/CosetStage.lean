/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:05:46 +08:00
-/
module

public import CatLib.FusionCategory.RelativeRestriction
public import CatLib.Models.FiniteGroupRepresentations.CosetComparison

/-! # Comparison at the fiber of an intermediate homogeneous space -/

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

variable [Finite G] [IsAlgClosed k] [NeZero (Nat.card G : k)]
attribute [local instance] subgroup_nonzero

local notation "N" => cosetRelativeCondensation k h
local notation "E" => cosetCondensation k (J)

/-- The partial condensation also commutes monoidally with the two
lax forgetful functors. -/
theorem cosetRelativeForget_monoidal :
    letI := LocalModules.restrictScalarsLaxMonoidal (cosetExtension k h).hom
    (cosetRelativeForget k h).hom.IsMonoidal :=
  LocalModules.relativeCondensationForget_monoidal (Z := (cosetAlgebra k K (J)).X)
    (cosetAlgebra_etale k G K) (cosetExtension k h).hom
    (cosetCondensation k K) (cosetAlgebra_etale k G H) (cosetRelativeIso k h)

/-- The quotient at the second step with target identified with the
chosen subgroup of the original group. -/
def cosetFiberQuotient :
    LocalModules.forget (cosetAlgebra k K (J)).X ⋙
      restrict k (J) ⋙ (T).equiv.functor ⟶
    (E).equiv.functor ⋙ (T).equiv.functor :=
  LocalModules.postProjection (restrict k (J)) (coset_transparent k (J))
    (cosetAlgebra_etale k K (J)) (restrict_dominant k (J)) (cosetCharacter k (J))
    (coset_dimension k (J)) (T).equiv.functor

instance cosetFiberQuotient_monoidal :
    (cosetFiberQuotient k h).IsMonoidal :=
  LocalModules.postProjection_monoidal (restrict k (J)) (coset_transparent k (J))
    (cosetAlgebra_etale k K (J)) (restrict_dominant k (J)) (cosetCharacter k (J))
    (coset_dimension k (J)) (T).equiv.functor

theorem cosetFiberQuotient_unit :
    (restrictInStages k h).hom.app (cosetAlgebra k G H).X ≫
      (restrict k (J) ⋙ (T).equiv.functor).map
        ((cosetQuotient k K).app (LocalModules.fromExtension (cosetExtension k h).hom).X ≫
          (cosetRelativeIso k h).hom.hom) ≫
      (cosetFiberQuotient k h).app (𝟙_ (LocalModules (cosetAlgebra k K (J)).X)) =
      (cosetCharacter k H).hom ≫ ε ((E).equiv.functor ⋙ (T).equiv.functor) := by
  rw [cosetQuotient_fiber]
  exact LocalModules.postProjection_fiber (restrict k (J)) (coset_transparent k (J))
    (cosetAlgebra_etale k K (J)) (restrict_dominant k (J)) (cosetCharacter k (J))
    (coset_dimension k (J)) (T).equiv.functor _ _ _ (cosetCharacter_fiber k h)

/-- Condensation in two steps realizes the same tensor functor on all
local modules as the direct restriction to the smaller subgroup. -/
def cosetStageComparison :
    { b : (cosetCondensation k H).equiv.functor ≅
        (N).equiv.functor ⋙ (E).equiv.functor ⋙ (T).equiv.functor //
      b.hom.IsMonoidal } :=
  LocalModules.descentInStages (Z := (cosetAlgebra k K (J)).X)
    (cosetAlgebra_etale k G K) (cosetAlgebra_etale k G H)
    (cosetExtension k h).hom (cosetCondensation k K) (cosetRelativeIso k h)
    (restrict k H) (coset_transparent k H) (restrict_dominant k H) (cosetCharacter k H)
    (coset_dimension k H) (restrict k K) (restrict k (J) ⋙ (T).equiv.functor)
    ((E).equiv.functor ⋙ (T).equiv.functor)
    (restrictInStages k h).hom (cosetQuotient k K) (cosetFiberQuotient k h)
    (cosetFiberQuotient_unit k h)

end CatLib.FiniteGroupRepresentations
