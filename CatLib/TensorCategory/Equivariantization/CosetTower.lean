/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:17:01 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.CosetComparison
public import CatLib.TensorCategory.Equivariantization.CosetAlgebra
public import CatLib.TensorCategory.Equivariantization.RestrictionTower

/-! # Algebra maps for a tower of equivariantizations

For nested subgroups, functions on the larger coset space form an
algebra over functions on the smaller one. Restricting to the fiber
and evaluating at the identity coset agrees with direct evaluation.
The comparison works without semisimplicity or normality.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory CategoricalGroupAction MonoidalCategory Functor.LaxMonoidal
open scoped SubgroupAction
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

universe u
variable (k : Type u) [Field k] {G : Type u} [Group G] [Finite G] {H K : Subgroup G}
    (h : H ≤ K) (C : Type*) [Category* C] [TensorCategory k C]
    [CategoricalGroupAction G C] [TensorGroupAction k G C]

local notation "J" => Subgroup.subgroupOf H K
local notation "T" => CategoryTheory.Equivalence.functor (reindexSubgroup h C)
local notation "T₀" => FiniteGroupRepresentations.braidedRestriction k
  (MulEquiv.symm (Subgroup.subgroupOfEquivOfLe h))
attribute [local instance] FiniteGroupRepresentations.precomposeBraided

/-- Pullback from the base of the projection of homogeneous spaces. -/
def cosetExtension : cosetAlgebra k K C ⟶ cosetAlgebra k H C :=
  (repInclusion k G C).mapMon.map (FiniteGroupRepresentations.cosetExtension k h)

@[simp] theorem cosetExtension_id (H : Subgroup G) :
    cosetExtension k (le_refl H) C = 𝟙 _ := by
  rw [cosetExtension, FiniteGroupRepresentations.cosetExtension_id,
    (repInclusion k G C).mapMon.map_id]

@[reassoc] theorem cosetExtension_comp {L : Subgroup G} (r : K ≤ L) :
    cosetExtension k r C ≫ cosetExtension k h C = cosetExtension k (h.trans r) C := by
  rw [cosetExtension, cosetExtension, cosetExtension, ← Functor.map_comp,
    FiniteGroupRepresentations.cosetExtension_comp]

/-- Restrict functions to the fiber of the identity coset. -/
def cosetFiberMap (H K : Subgroup G) :
    (restrict K C).mapMon.obj (cosetAlgebra k H C) ⟶ cosetAlgebra k (H.subgroupOf K) C :=
  mapAlgebraAcross (repRestriction k K C).hom (FiniteGroupRepresentations.cosetAlgebra k G H)
    (FiniteGroupRepresentations.cosetFiberMap k H K)

theorem cosetExtension_fiber :
    (restrict K C).map (cosetExtension k h C).hom ≫ (cosetFiberMap k C H K).hom =
      (cosetCharacter k K C).hom ≫ MonObj.one (X := (cosetAlgebra k (J) C).X) :=
  mapAugmentation_fiber (repRestriction k K C).hom
    (FiniteGroupRepresentations.cosetCharacter k K)
    (FiniteGroupRepresentations.cosetExtension k h)
    (FiniteGroupRepresentations.cosetFiberMap k H K)
    (FiniteGroupRepresentations.cosetExtension_fiber k h)

@[simp] theorem cosetCharacter_hom (H : Subgroup G) :
    (cosetCharacter k H C).hom =
      (repInclusion k H C).map (FiniteGroupRepresentations.cosetCharacter k H).hom ≫
        inv (ε (repInclusion k H C)) := by
  rw [cosetCharacter, mapAugmentation_hom]
  exact Category.id_comp _

@[simp] theorem cosetFiberMap_hom (H K : Subgroup G) :
    (cosetFiberMap k C H K).hom =
      (repInclusion k K C).map (FiniteGroupRepresentations.cosetFiberMap k H K).hom := by
  rw [cosetFiberMap, mapAlgebraAcross_hom]
  exact Category.id_comp _

/-- For any subgroup, the restriction of an extension to its orbit
over the identity is the extension for the corresponding intersections. -/
@[reassoc]
theorem cosetFiberMap_naturality (L : Subgroup G) :
    (restrict L C).map (cosetExtension k h C).hom ≫ (cosetFiberMap k C H L).hom =
      (cosetFiberMap k C K L).hom ≫
        (cosetExtension k (Subgroup.subgroupOf_mono L h) C).hom := by
  have p := congrArg (repInclusion k L C).map
    (FiniteGroupRepresentations.cosetFiberMap_naturality k h L)
  rw [Functor.map_comp, Functor.map_comp] at p
  rw [cosetFiberMap_hom, cosetFiberMap_hom]
  exact p

/-- Evaluating the fiber at its identity coset agrees with the original
character, after reindexing from the iterated subgroup. -/
theorem cosetCharacter_fiber :
    (restrictInStages h C).hom.app (cosetAlgebra k H C).X ≫
      (T).map ((restrict (J) C).map (cosetFiberMap k C H K).hom ≫
        (cosetCharacter k (J) C).hom) =
      (cosetCharacter k H C).hom ≫ ε (T) := by
  let f := (FiniteGroupRepresentations.cosetFiberMap k H K).hom
  let χ := (FiniteGroupRepresentations.cosetCharacter k (J)).hom
  let W := FiniteGroupRepresentations.restrict k (J)
  have e : (T₀).equiv.functor.map (W.map f ≫ χ) =
      (FiniteGroupRepresentations.cosetCharacter k H).hom := by
    have e := FiniteGroupRepresentations.cosetCharacter_fiber k h
    change 𝟙 _ ≫ (T₀).equiv.functor.map (W.map f ≫ χ) =
      (FiniteGroupRepresentations.cosetCharacter k H).hom ≫ 𝟙 _ at e
    rwa [Category.id_comp, Category.comp_id] at e
  rw [cosetFiberMap_hom, cosetCharacter_hom, cosetCharacter_hom, ← e]
  simp only [Functor.map_comp, Functor.map_inv]
  change 𝟙 _ ≫ _ = _ ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id, Category.assoc]
  rfl

end CatLib.EquivariantObject
