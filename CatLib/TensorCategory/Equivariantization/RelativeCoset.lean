/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:20:40 +08:00
-/
module

public import CatLib.FusionCategory.AugmentedInStages
public import CatLib.TensorCategory.Equivariantization.CosetTower
public import CatLib.TensorCategory.Equivariantization.SubgroupCondensation

/-! # Condensing the base of a homogeneous space in an equivariantization

Condensing the functions on the base of a projection of homogeneous
spaces carries its relative algebra to the functions on the fiber.
This realizes the first stage of descent on all local modules.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory CategoricalGroupAction MonoidalCategory Limits
open scoped SubgroupAction Classical CategoryTheory.Obj
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

universe u
variable (k : Type u) [Field k] [IsAlgClosed k] {G : Type u} [Group G] [Fintype G]
    [NeZero (Fintype.card G : k)] {H K : Subgroup G} (h : H ≤ K) (C : Type*) [Category* C]
    [FusionCategory k C] [BraidedCategory C] [CategoricalGroupAction G C]
    [TensorGroupAction k G C] [IsBraidedGroupAction G C]

local notation "J" => Subgroup.subgroupOf H K
local notation "Y" => cosetAlgebra k H C
local notation "Fiber" => cosetAlgebra k (J) C
local notation "E" => cosetCondensation k K C
local notation "u₀" => Mon.Hom.hom (cosetExtension k h C)

/-- The componentwise quotient to the identity coset. -/
def cosetQuotient (H : Subgroup G) :
    LocalModules.forget (cosetAlgebra k H C).X ⋙ restrict H C ⟶
      (cosetCondensation k H C).equiv.functor :=
  LocalModules.augmentedProjection (restrict H C) (cosetAlgebra_transparent k H C)
    (cosetAlgebra_etale k H C) (dominant_restrict H C) (cosetCharacter k H C)
    (coset_dimension k H C)

instance cosetQuotient_monoidal (H : Subgroup G) :
    (cosetQuotient k C H).IsMonoidal :=
  LocalModules.augmentedProjection_monoidal (restrict H C) (cosetAlgebra_transparent k H C)
    (cosetAlgebra_etale k H C) (dominant_restrict H C) (cosetCharacter k H C)
    (coset_dimension k H C)

instance cosetQuotient_app_epi (H : Subgroup G) (X : LocalModules (cosetAlgebra k H C).X) :
    Epi ((cosetQuotient k C H).app X) :=
  LocalModules.augmentedProjection_epi (restrict H C) (cosetAlgebra_transparent k H C)
    (cosetAlgebra_etale k H C) (dominant_restrict H C) (cosetCharacter k H C)
    (coset_dimension k H C) X

instance cosetQuotient_epi (H : Subgroup G) : Epi (cosetQuotient k C H) :=
  NatTrans.epi_of_epi_app _

omit [BraidedCategory C] [IsBraidedGroupAction G C] in
include h in
theorem coset_relative_dimension :
    fusionFPDim k (Y).X = fusionFPDim k (cosetAlgebra k K C).X * fusionFPDim k (Fiber).X := by
  rw [fpDim_cosetAlgebra, fpDim_cosetAlgebra, fpDim_cosetAlgebra, ← Nat.cast_mul, mul_comm]
  exact congrArg (Nat.cast : ℕ → ℝ) (Subgroup.relIndex_mul_index h).symm

/-- Descending the extension gives the algebra of functions on its fiber. -/
def cosetRelativeIso :
    (E).equiv.functor.mapMon.obj (LocalModules.fromExtension (u₀)).toMon ≅ (Fiber) :=
  LocalModules.relativeAlgebraIso (restrict K C) (cosetAlgebra_transparent k K C)
    (cosetAlgebra_etale k K C) (dominant_restrict K C) (cosetCharacter k K C)
    (coset_dimension k K C) (u₀) (cosetFiberMap k C H K) (cosetExtension_fiber k h C)
    (cosetAlgebra_etale k H C) (cosetAlgebra_etale k (J) C) (coset_relative_dimension k h C)

/-- This is the unique identification sending the quotient to restriction
of functions to the fiber. -/
theorem cosetRelativeIso_unique
    (i : (E).equiv.functor.mapMon.obj (LocalModules.fromExtension (u₀)).toMon ≅ (Fiber)) :
    i = cosetRelativeIso k h C ↔
      (cosetQuotient k C K).app (LocalModules.fromExtension (u₀)).X ≫ i.hom.hom =
        (cosetFiberMap k C H K).hom :=
  LocalModules.relativeAlgebraIso_unique (restrict K C) (cosetAlgebra_transparent k K C)
    (cosetAlgebra_etale k K C) (dominant_restrict K C) (cosetCharacter k K C)
    (coset_dimension k K C) (u₀) (cosetFiberMap k C H K) (cosetExtension_fiber k h C)
    (cosetAlgebra_etale k H C) (cosetAlgebra_etale k (J) C) (coset_relative_dimension k h C) i

@[reassoc]
theorem cosetQuotient_fiber :
    (cosetQuotient k C K).app (LocalModules.fromExtension (u₀)).X ≫
      (cosetRelativeIso k h C).hom.hom = (cosetFiberMap k C H K).hom :=
  (cosetRelativeIso_unique k h C _).mp rfl

/-- Partial condensation transports all modules on the total space to
modules on the fiber, including the braiding and tensor product. -/
def cosetRelativeCondensation :
    LinearBraidedEquivalence k (LocalModules (Y).X) (LocalModules (Fiber).X) :=
  LocalModules.relativeCondensation (cosetAlgebra_etale k K C) (u₀)
    (E) (cosetAlgebra_etale k H C) (cosetRelativeIso k h C)

/-- Forgetting the fiber module structure recovers the first condensation
applied after restriction of scalars. -/
def cosetRelativeForget :
    (cosetRelativeCondensation k h C).equiv.functor ⋙ LocalModules.forget (Fiber).X ≅
      LocalModules.restrictScalars (u₀) ⋙ (E).equiv.functor :=
  LocalModules.relativeCondensationForget (Z := (Fiber).X) (cosetAlgebra_etale k K C) (u₀)
    (E) (cosetAlgebra_etale k H C) (cosetRelativeIso k h C)

end CatLib.EquivariantObject
