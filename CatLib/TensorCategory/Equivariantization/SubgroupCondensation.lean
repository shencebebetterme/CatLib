/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:39:31 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Isomorphic
public import CatLib.TensorCategory.Equivariantization.CosetAlgebra
public import CatLib.TensorCategory.Equivariantization.SubgroupDominance
public import CatLib.TensorCategory.Equivariantization.Dimension
public import CatLib.FusionCategory.TransparentComparison

/-! # Condensing a coset algebra restricts the group action

For a braided tensor action on a fusion category and a subgroup `H ≤ G`,
evaluation at the identity coset identifies modules over functions on `G/H`
in `Cᴳ` with `Cᴴ`. The comparison is a linear braided equivalence, and
takes the free module functor to restriction of equivariant objects.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory CategoricalGroupAction MonoidalCategory
open scoped SubgroupAction FiniteGroupRepresentations Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

universe u
variable (k : Type u) [Field k] [IsAlgClosed k] {G : Type u} [Group G] [Fintype G]
    [NeZero (Fintype.card G : k)] (H : Subgroup G) (C : Type*) [Category* C]
    [FusionCategory k C] [CategoricalGroupAction G C] [TensorGroupAction k G C]

namespace SubgroupAction

scoped instance natCard_neZero : NeZero (Nat.card G : k) := by
  rw [Nat.card_eq_fintype_card]
  infer_instance

scoped instance subgroup_neZero : NeZero (Fintype.card H : k) := by
  rw [← Nat.card_eq_fintype_card]
  exact FiniteGroupRepresentations.subgroup_nonzero k H

end SubgroupAction

local notation "Alg" => cosetAlgebra k H C

/-- The coset algebra has dimension the subgroup index. -/
theorem fpDim_cosetAlgebra : fusionFPDim k (Alg).X = H.index := by
  let F := repInclusion k G C
  exact (fusionFPDim_map k F (fun X Y => (Functor.Monoidal.μIso F X Y).symm)
    (Functor.Monoidal.εIso F).symm (FiniteGroupRepresentations.cosetAlgebra k G H).X).trans
      (FiniteGroupRepresentations.fpDim_cosetClass k H)

/-- The dimension drop of restriction is precisely the coset algebra dimension. -/
theorem coset_dimension :
    fusionGlobalFPDim (C := EquivariantObject G C) k / fusionFPDim k (Alg).X =
      fusionGlobalFPDim (C := EquivariantObject H C) k := by
  rw [fpDim_cosetAlgebra, div_eq_iff (Nat.cast_ne_zero.mpr Subgroup.index_ne_zero_of_finite),
    globalFPDim, globalFPDim, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    ← H.card_mul_index, Nat.cast_mul, mul_right_comm]

variable [BraidedCategory C] [IsBraidedGroupAction G C]

/-- All right modules over the coset algebra are local, and their ambient
braiding corresponds to that of subgroup-equivariant objects. -/
def cosetModuleEquivalence :
    letI := RightModules.braidedOfTransparent (Alg).X (cosetAlgebra_transparent k H C)
    LinearBraidedEquivalence k (RightModules (Alg).X) (EquivariantObject H C) :=
  RightModules.augmentedEquivalence (k := k) (A := (Alg).X) (restrict H C)
    (cosetAlgebra_transparent k H C) (cosetAlgebra_etale k H C)
    (dominant_restrict H C) (cosetCharacter k H C) (coset_dimension k H C)

/-- Condensation at the coset algebra is equivariantization by the subgroup. -/
def cosetCondensation :
    LinearBraidedEquivalence k (LocalModules (Alg).X) (EquivariantObject H C) :=
  LocalModules.augmentedEquivalence (k := k) (A := (Alg).X) (restrict H C)
    (cosetAlgebra_transparent k H C) (cosetAlgebra_etale k H C)
    (dominant_restrict H C) (cosetCharacter k H C) (coset_dimension k H C)

/-- The free-module comparison recovers the original restriction functor. -/
def freeCosetCondensation :
    letI := RightModules.braidedOfTransparent (Alg).X (cosetAlgebra_transparent k H C)
    (rightModuleMonad (Alg).X).free ⋙ (cosetModuleEquivalence k H C).equiv.functor ≅ restrict H C :=
  RightModules.augmentedEquivalenceFreeIso (k := k) (A := (Alg).X) (restrict H C)
    (cosetAlgebra_transparent k H C) (cosetAlgebra_etale k H C)
    (dominant_restrict H C) (cosetCharacter k H C) (coset_dimension k H C)

instance freeCosetCondensation_monoidal :
    letI := RightModules.braidedOfTransparent (Alg).X (cosetAlgebra_transparent k H C)
    NatTrans.IsMonoidal (freeCosetCondensation k H C).hom :=
  RightModules.augmentedEquivalence_free_monoidal (k := k) (A := (Alg).X) (restrict H C)
    (cosetAlgebra_transparent k H C) (cosetAlgebra_etale k H C)
    (dominant_restrict H C) (cosetCharacter k H C) (coset_dimension k H C)

/-- Free local modules correspond monoidally to restriction as well. -/
def freeLocalCosetCondensation :
    LocalModules.freeOn (𝟭 _) (Alg).X (cosetAlgebra_transparent k H C) ⋙
      (cosetCondensation k H C).equiv.functor ≅ restrict H C :=
  LocalModules.augmentedEquivalenceFreeIso (k := k) (A := (Alg).X) (restrict H C)
    (cosetAlgebra_transparent k H C) (cosetAlgebra_etale k H C)
    (dominant_restrict H C) (cosetCharacter k H C) (coset_dimension k H C)

instance freeLocalCosetCondensation_monoidal :
    NatTrans.IsMonoidal (freeLocalCosetCondensation k H C).hom :=
  LocalModules.augmentedEquivalence_free_monoidal (k := k) (A := (Alg).X) (restrict H C)
    (cosetAlgebra_transparent k H C) (cosetAlgebra_etale k H C)
    (dominant_restrict H C) (cosetCharacter k H C) (coset_dimension k H C)

/-- The comparison also respects the underlying functor to the original
category, with all tensor constraints. -/
theorem freeLocalCosetForget :
    MonoidallyIsomorphic
      (LocalModules.freeOn (𝟭 _) (Alg).X (cosetAlgebra_transparent k H C) ⋙
        (cosetCondensation k H C).equiv.functor ⋙ forget H C)
      (forget G C) := by
  let L := LocalModules.freeOn (𝟭 _) (Alg).X (cosetAlgebra_transparent k H C)
  let E := (cosetCondensation k H C).equiv.functor
  have i : MonoidallyIsomorphic (L ⋙ E) (restrict H C) :=
    ⟨freeLocalCosetCondensation k H C, freeLocalCosetCondensation_monoidal k H C⟩
  exact (MonoidallyIsomorphic.assoc L E (forget H C)).symm.trans
    ((i.whiskerRight (forget H C)).trans ⟨restrictForget H C, restrictForget_monoidal H C⟩)

end CatLib.EquivariantObject
