/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:12:39 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.Subgroup
public import CatLib.TensorCategory.BraidedAutoequivalence

/-! # Coherence of subgroup restriction

The iterated subgroup and the original subgroup act by the same
functors. Reindexing equivariant structures identifies the two categories,
with identity maps on all carriers, tensors, and units.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory CategoricalGroupAction Limits MonoidalCategory
open scoped SubgroupAction
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

variable {G : Type*} [Group G] {H K : Subgroup G} (h : H ≤ K)
    (C : Type*) [Category* C] [CategoricalGroupAction G C]

local notation "J" => Subgroup.subgroupOf H K

/-- Reindex equivariant structures using the canonical identification
of the subgroup of the intermediate group with the original subgroup. -/
def reindexSubgroup : EquivariantObject (J) C ≌ EquivariantObject H C where
  functor := {
    obj X := ⟨X.obj, fun a => X.u ⟨⟨a, h a.property⟩, a.property⟩,
      fun a b => X.mul ⟨⟨a, h a.property⟩, a.property⟩ ⟨⟨b, h b.property⟩, b.property⟩⟩
    map f := ⟨f.hom, fun a => f.comm ⟨⟨a, h a.property⟩, a.property⟩⟩ }
  inverse := {
    obj X := ⟨X.obj, fun a => X.u ⟨a.val.val,a.property⟩,
      fun a b => X.mul ⟨a.val.val,a.property⟩ ⟨b.val.val,b.property⟩⟩
    map f := ⟨f.hom, fun a => f.comm ⟨a.val.val,a.property⟩⟩ }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

local notation "T" => CategoryTheory.Equivalence.functor (reindexSubgroup h C)

instance [Preadditive C] [HasBinaryProducts C] : (T).Additive where
  map_add := by intros; rfl

instance (k : Type*) [Semiring k] [Preadditive C] [HasBinaryProducts C] [Linear k C]
    [∀ g : G, (act C g).Linear k] : (T).Linear k where
  map_smul := by intros; rfl

/-- Restrict equivariance along an inclusion of subgroups of the same group. -/
abbrev restrictLE : EquivariantObject K C ⥤ EquivariantObject H C :=
  restrict (J) C ⋙ (T)

/-- The comparison from direct to successive restriction. -/
def restrictInStages : restrict H C ≅ restrict K C ⋙ restrictLE h C := Iso.refl _

/-- The comparison for three nested subgroups. -/
def restrictLEComp {L : Subgroup G} (r : K ≤ L) :
    restrictLE (h.trans r) C ≅ restrictLE r C ⋙ restrictLE h C := Iso.refl _

/-- Restriction along the reflexive inclusion is the identity. -/
def restrictLEId (H : Subgroup G) : restrictLE (le_refl H) C ≅ 𝟭 (EquivariantObject H C) :=
  Iso.refl _

/-- Both decompositions into three restrictions induce the same comparison. -/
theorem restrictInStages_assoc {L : Subgroup G} (r : K ≤ L) :
    restrictInStages h C ≪≫ Functor.isoWhiskerRight (restrictInStages r C) (restrictLE h C) ≪≫
      Functor.associator (restrict L C) (restrictLE r C) (restrictLE h C) =
    restrictInStages (h.trans r) C ≪≫ Functor.isoWhiskerLeft (restrict L C) (restrictLEComp h C r) := by
  ext X
  simp [restrictInStages, restrictLEComp]
  rfl

theorem restrictInStages_unit (H : Subgroup G) :
    restrictInStages (le_refl H) C ≪≫ Functor.isoWhiskerLeft (restrict H C) (restrictLEId C H) ≪≫
      (restrict H C).rightUnitor = Iso.refl (restrict H C) := by
  ext X
  simp [restrictInStages, restrictLEId]

variable [MonoidalCategory C] [MonoidalGroupAction G C]

instance : (T).Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := Iso.refl _
    μIso _ _ := Iso.refl _
    μIso_hom_natural_left _ _ := by simp; rfl
    μIso_hom_natural_right _ _ := by simp; rfl
    associativity _ _ _ := by simp; rfl
    left_unitality _ := by simp; rfl
    right_unitality _ := by simp; rfl }

instance restrictInStages_monoidal : (restrictInStages h C).hom.IsMonoidal where
  unit := by
    change 𝟙 _ ≫ 𝟙 _ = (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _
    simp
  tensor X Y := by
    change 𝟙 _ ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _
    simp

instance restrictLEComp_monoidal {L : Subgroup G} (r : K ≤ L) :
    (restrictLEComp h C r).hom.IsMonoidal where
  unit := by
    change (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _
    simp
  tensor X Y := by
    change (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ (𝟙 _ ≫ 𝟙 _) ≫ (𝟙 _ ≫ 𝟙 _)
    simp

instance restrictLEId_monoidal (H : Subgroup G) : (restrictLEId C H).hom.IsMonoidal where
  unit := by
    change (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _
    simp
  tensor X Y := by
    change (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _
    simp

variable [BraidedCategory C] [IsBraidedGroupAction G C]

instance : (T).Braided where
  braided X Y := by
    change 𝟙 _ ≫ _ = _ ≫ 𝟙 _
    rw [Category.id_comp,Category.comp_id]
    rfl

/-- Reindexing is a linear braided equivalence with its original tensor constraints. -/
def braidedReindexSubgroup (k : Type*) [CommSemiring k] [Preadditive C] [HasBinaryProducts C]
    [Linear k C] [∀ g : G, (act C g).Linear k] :
    LinearBraidedEquivalence k (EquivariantObject (J) C) (EquivariantObject H C) where
  equiv := reindexSubgroup h C

end CatLib.EquivariantObject
