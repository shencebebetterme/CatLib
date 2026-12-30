/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:22:40 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.StageLift
public import CatLib.FusionCategory.RelativeRestriction
public import CatLib.TensorCategory.Equivariantization.RelativeCoset

/-! # Equivariant condensation in stages

Given any subgroup chain, direct condensation and condensation in two
steps agree by a monoidal natural isomorphism on all local modules. The
comparison lifts uniquely to identify the two free module functors.
The two quotient maps determine the comparison on all objects and
give coherent changes between arbitrary intermediate subgroups.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory CategoricalGroupAction MonoidalCategory Limits Functor.LaxMonoidal
open scoped SubgroupAction Classical CategoryTheory.Obj
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

universe u
variable (k : Type u) [Field k] [IsAlgClosed k] {G : Type u} [Group G] [Fintype G]
    [NeZero (Fintype.card G : k)] {H K : Subgroup G} (h : H ≤ K) (C : Type*) [Category* C]
    [FusionCategory k C] [BraidedCategory C] [CategoricalGroupAction G C]
    [TensorGroupAction k G C] [IsBraidedGroupAction G C]

local notation "J" => Subgroup.subgroupOf H K
local notation "Y" => cosetAlgebra k H C
local notation "Fiber" => cosetAlgebra k (J) C
local notation "N" => cosetRelativeCondensation k h C
local notation "U" => cosetCondensation k (J) C
local notation "T" => braidedReindexSubgroup h C k
local notation "R" => LinearBraidedEquivalence.trans (U) (T)
local notation "u₀" => Mon.Hom.hom (cosetExtension k h C)

/-- The first condensation intertwines the lax monoidal structures of
forgetting the fiber and restricting scalars. -/
theorem cosetRelativeForget_monoidal :
    letI := LocalModules.restrictScalarsLaxMonoidal (u₀)
    (cosetRelativeForget k h C).hom.IsMonoidal :=
  LocalModules.relativeCondensationForget_monoidal (Z := (Fiber).X)
    (cosetAlgebra_etale k K C) (u₀) (cosetCondensation k K C)
    (cosetAlgebra_etale k H C) (cosetRelativeIso k h C)

/-- The linear braided equivalence obtained by condensing the base
first and then the fiber. -/
def cosetCondensationInStages :
    LinearBraidedEquivalence k (LocalModules (Y).X) (EquivariantObject H C) :=
  (N).trans (R)

/-- The two quotient maps, composed along the two stages of restriction.
The inverse forgetful comparison identifies the output of the first
quotient with the module to which the second quotient applies. -/
def cosetProjectionInStages :
    LocalModules.forget (Y).X ⋙ restrict H C ⟶
      (cosetCondensationInStages k h C).equiv.functor :=
  Functor.whiskerRight
      (Functor.whiskerLeft (LocalModules.restrictScalars (u₀)) (cosetQuotient k C K) ≫
        (cosetRelativeForget k h C).inv) (restrictLE h C) ≫
    Functor.whiskerLeft (N).equiv.functor
      (Functor.whiskerRight (cosetQuotient k C (J)) (T).equiv.functor)

/-- The comparison is defined on all local modules, with the chosen
monoidal structures, independently of coset representatives. -/
def cosetStageComparison :
    { i : (cosetCondensation k H C).equiv.functor ≅
        (cosetCondensationInStages k h C).equiv.functor //
      i.hom.IsMonoidal ∧ (cosetQuotient k C H) ≫ i.hom = cosetProjectionInStages k h C } := by
  let q := LocalModules.postProjection (restrict (J) C) (cosetAlgebra_transparent k (J) C)
    (cosetAlgebra_etale k (J) C) (dominant_restrict (J) C) (cosetCharacter k (J) C)
    (coset_dimension k (J) C) (T).equiv.functor
  have eq : (restrictInStages h C).hom.app (Y).X ≫
      (restrictLE h C).map ((cosetQuotient k C K).app (LocalModules.fromExtension (u₀)).X ≫
        (cosetRelativeIso k h C).hom.hom) ≫ q.app (𝟙_ (LocalModules (Fiber).X)) =
      (cosetCharacter k H C).hom ≫ ε (R).equiv.functor := by
    rw [cosetQuotient_fiber]
    exact LocalModules.postProjection_fiber (restrict (J) C) (cosetAlgebra_transparent k (J) C)
      (cosetAlgebra_etale k (J) C) (dominant_restrict (J) C) (cosetCharacter k (J) C)
      (coset_dimension k (J) C) (T).equiv.functor _ _ _ (cosetCharacter_fiber k h C)
  let b := LocalModules.descentWithProjection (Z := (Fiber).X)
    (cosetAlgebra_etale k K C) (cosetAlgebra_etale k H C)
    (u₀) (cosetCondensation k K C) (cosetRelativeIso k h C)
    (restrict H C) (cosetAlgebra_transparent k H C) (dominant_restrict H C)
    (cosetCharacter k H C) (coset_dimension k H C) (restrict K C)
    (restrictLE h C) (R).equiv.functor (restrictInStages h C).hom (cosetQuotient k C K) q eq
  refine ⟨b.1, b.2.1, NatTrans.ext (funext fun X => ?_)⟩
  refine (b.2.2 X).trans ?_
  let f := (cosetQuotient k C K).app ((LocalModules.restrictScalars (u₀)).obj X)
  let g := (cosetRelativeForget k h C).inv.app X
  let t := (T).equiv.functor.map ((cosetQuotient k C (J)).app ((N).equiv.functor.obj X))
  change 𝟙 _ ≫ (restrictLE h C).map f ≫ (restrictLE h C).map g ≫ 𝟙 _ ≫ t =
    (restrictLE h C).map (f ≫ g) ≫ t
  rw [Category.id_comp, Category.id_comp, Functor.map_comp, Category.assoc]

local notation "i₀" => Subtype.val (cosetStageComparison k h C)

instance cosetProjectionInStages_monoidal :
    (cosetProjectionInStages k h C).IsMonoidal := by
  let : (i₀).hom.IsMonoidal := (cosetStageComparison k h C).2.1
  rw [← (cosetStageComparison k h C).2.2]
  infer_instance

/-- The successive quotients determine the comparison uniquely, even
among transformations not assumed monoidal or invertible. -/
theorem eq_cosetStageComparison (j : (cosetCondensation k H C).equiv.functor ⟶
    (cosetCondensationInStages k h C).equiv.functor) :
    j = (i₀).hom ↔ cosetQuotient k C H ≫ j = cosetProjectionInStages k h C := by
  have e := (cosetStageComparison k h C).2.2
  exact ⟨fun t => (congrArg (cosetQuotient k C H ≫ ·) t).trans e,
    fun t => (cancel_epi (cosetQuotient k C H)).mp (t.trans e.symm)⟩

section Change
variable {K' K'' : Subgroup G} (h' : H ≤ K') (h'' : H ≤ K'')

/-- A change of the intermediate subgroup, with no nesting assumption
on the two subgroups. -/
def cosetChangeStage :
    (cosetCondensationInStages k h C).equiv.functor ≅
      (cosetCondensationInStages k h' C).equiv.functor :=
  (i₀).symm ≪≫ (cosetStageComparison k h' C).1

instance cosetChangeStage_monoidal : (cosetChangeStage k h C h').hom.IsMonoidal := by
  let : (i₀).hom.IsMonoidal := (cosetStageComparison k h C).2.1
  let : (cosetStageComparison k h' C).1.hom.IsMonoidal := (cosetStageComparison k h' C).2.1
  simp only [cosetChangeStage, Iso.trans_hom, Iso.symm_hom]
  infer_instance

/-- The change of stage is characterized by carrying one successive
quotient to the other. -/
theorem eq_cosetChangeStage (j : (cosetCondensationInStages k h C).equiv.functor ⟶
    (cosetCondensationInStages k h' C).equiv.functor) :
    j = (cosetChangeStage k h C h').hom ↔
      cosetProjectionInStages k h C ≫ j = cosetProjectionInStages k h' C := by
  rw [← (cosetStageComparison k h C).2.2, Category.assoc, ← eq_cosetStageComparison]
  simp [cosetChangeStage, Iso.eq_inv_comp]

@[reassoc] theorem cosetProjectionInStages_change :
    cosetProjectionInStages k h C ≫ (cosetChangeStage k h C h').hom =
      cosetProjectionInStages k h' C :=
  (eq_cosetChangeStage k h C h' _).mp rfl

@[simp] theorem cosetChangeStage_self :
    (cosetChangeStage k h C h).hom = 𝟙 _ := by
  simp [cosetChangeStage]

/-- Chains of compatible comparisons are compatible with composition. -/
@[reassoc (attr := simp)]
theorem cosetChangeStage_comp :
    (cosetChangeStage k h C h').hom ≫ (cosetChangeStage k h' C h'').hom =
      (cosetChangeStage k h C h'').hom := by
  simp [cosetChangeStage]

end Change

/-- On the second free functor, the comparison includes reindexing the
iterated subgroup as a subgroup of the original group. -/
def freeCosetFiber :
    LocalModules.freeOn (𝟭 _) (Fiber).X (cosetAlgebra_transparent k (J) C) ⋙
      (R).equiv.functor ≅ restrictLE h C :=
  (Functor.associator _ (U).equiv.functor (T).equiv.functor).symm ≪≫
    Functor.isoWhiskerRight (freeLocalCosetCondensation k (J) C) (T).equiv.functor

instance freeCosetFiber_monoidal : (freeCosetFiber k h C).hom.IsMonoidal := by
  simp only [freeCosetFiber, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom]
  infer_instance

local notation "L" => LocalModules.freeOn (𝟭 _) (Mon.X (Y)) (cosetAlgebra_transparent k H C)
local notation "L'" => LocalModules.freeOn (𝟭 _) (Mon.X (Fiber)) (cosetAlgebra_transparent k (J) C)

/-- The unique comparison of free modules compatible with the monoidal
identification after both condensations. -/
theorem freeCosetRelative :
    ∃! e : (L) ⋙ (N).equiv.functor ≅ restrict K C ⋙ (L'),
      e.hom.IsMonoidal ∧
      Functor.whiskerRight e.hom (R).equiv.functor =
        (MonoidalQuotient.freeComparison (cosetStageComparison k h C).1
          (freeLocalCosetCondensation k H C) (restrictInStages h C)
          (freeCosetFiber k h C)).hom := by
  let : (i₀).hom.IsMonoidal := (cosetStageComparison k h C).2.1
  exact MonoidalQuotient.existsUnique_freeComparison (cosetStageComparison k h C).1
    (freeLocalCosetCondensation k H C) (restrictInStages h C) (freeCosetFiber k h C)

end CatLib.EquivariantObject
