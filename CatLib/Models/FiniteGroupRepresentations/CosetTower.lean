/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:42:13 +08:00
-/
module

public import CatLib.FusionCategory.AugmentedInStages
public import CatLib.FusionCategory.RelativeCondensation
public import CatLib.Models.FiniteGroupRepresentations.CosetCondensation

/-! # Algebra descent along an arbitrary subgroup tower

For `H ≤ K ≤ G`, functions on `G/H` form an algebra over functions on
`G/K`. Condensation along the latter algebra restricts the former to
the fiber `K/H`, with its natural `K`-action. No normality is required.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteGroupRepresentations
open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

universe u
variable {G : Type u} [Group G] {H K : Subgroup G}

/-- The projection of homogeneous spaces in a subgroup tower. -/
def cosetProjection (h : H ≤ K) : (G ⧸ H) →[G] G ⧸ K :=
  ⟨Subgroup.quotientMapOfLE h,fun g z => by
    induction z using QuotientGroup.induction_on with
    | _ a => rfl⟩

/-- The orbit of the identity coset under a subgroup. -/
def cosetFiber (H K : Subgroup G) : (K ⧸ H.subgroupOf K) →[K] G ⧸ H where
  toFun := Quotient.map' K.subtype fun a b => by
    simp_rw [QuotientGroup.leftRel_eq]
    exact fun p => p
  map_smul' g z := by
    induction z using QuotientGroup.induction_on with
    | _ a => rfl

variable (k : Type u) [Field k] [Finite G]
attribute [local instance] precomposeBraided restrict_additive restrict_linear

/-- Pull functions back along the projection `G/H → G/K`. -/
def cosetExtension (h : H ≤ K) : cosetAlgebra k G K ⟶ cosetAlgebra k G H :=
  FiniteAction.pullback k (cosetProjection h)

/-- Restrict functions to the fiber of the projection. -/
def cosetFiberMap (H K : Subgroup G) :
    (restrict k K).mapMon.obj (cosetAlgebra k G H) ⟶ cosetAlgebra k K (H.subgroupOf K) :=
  FiniteAction.pullback k (cosetFiber H K)

@[simp] theorem cosetExtension_id (H : Subgroup G) :
    cosetExtension k (le_refl H) = 𝟙 _ := by
  ext
  funext x
  induction x using QuotientGroup.induction_on with
  | _ g => rfl

@[reassoc] theorem cosetExtension_comp {L : Subgroup G} (h : H ≤ K) (r : K ≤ L) :
    cosetExtension k r ≫ cosetExtension k h = cosetExtension k (h.trans r) := by
  ext
  funext x
  induction x using QuotientGroup.induction_on with
  | _ g => rfl

/-- Pullback along an inclusion of subgroups commutes with restricting
functions to any orbit through the identity coset. -/
@[reassoc] theorem cosetFiberMap_naturality (h : H ≤ K) (L : Subgroup G) :
    (restrict k L).map (cosetExtension k h).hom ≫ (cosetFiberMap k H L).hom =
      (cosetFiberMap k K L).hom ≫ (cosetExtension k (Subgroup.subgroupOf_mono L h)).hom := by
  ext
  funext x
  induction x using QuotientGroup.induction_on with
  | _ g => rfl

theorem cosetExtension_fiber (h : H ≤ K) :
    (restrict k K).map (cosetExtension k h).hom ≫ (cosetFiberMap k H K).hom =
      (cosetCharacter k K).hom ≫ MonObj.one (X := (cosetAlgebra k K (H.subgroupOf K)).X) := by
  apply Action.hom_ext
  apply InducedCategory.hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  funext x
  induction x using QuotientGroup.induction_on with
  | _ a =>
    change f ((a : G) : G ⧸ K) = f ((1 : G) : G ⧸ K)
    exact congrArg f (QuotientGroup.eq.mpr (by simp))

variable [IsAlgClosed k] [NeZero (Nat.card G : k)]
attribute [local instance] subgroup_nonzero

/-- The relative algebra of `G/H → G/K` descends to functions on `K/H`. -/
def cosetRelativeIso (h : H ≤ K) :
    (cosetCondensation k K).equiv.functor.mapMon.obj
      (LocalModules.fromExtension (cosetExtension k h).hom).toMon ≅
    cosetAlgebra k K (H.subgroupOf K) := by
  have size : fusionFPDim k (cosetAlgebra k G H).X =
      fusionFPDim k (cosetAlgebra k G K).X *
        fusionFPDim k (cosetAlgebra k K (H.subgroupOf K)).X := by
    change CondensableAlgebraClass.fpDim (cosetClass k H) =
      CondensableAlgebraClass.fpDim (cosetClass k K) *
        CondensableAlgebraClass.fpDim (cosetClass k (H.subgroupOf K))
    rw [fpDim_cosetClass,fpDim_cosetClass,fpDim_cosetClass,← Nat.cast_mul,mul_comm]
    exact congrArg (Nat.cast : ℕ → ℝ) (Subgroup.relIndex_mul_index h).symm
  exact LocalModules.relativeAlgebraIso (restrict k K) (coset_transparent k K)
    (cosetAlgebra_etale k G K) (restrict_dominant k K) (cosetCharacter k K)
    (coset_dimension k K) (cosetExtension k h).hom (cosetFiberMap k H K)
    (cosetExtension_fiber k h) (cosetAlgebra_etale k G H)
    (cosetAlgebra_etale k K (H.subgroupOf K)) size

/-- The first step of a tower on module categories. Local modules over
functions on `G/H` become local modules over functions on `K/H` in `Rep(K)`. -/
def cosetRelativeCondensation (h : H ≤ K) :
    LinearBraidedEquivalence k (LocalModules (cosetAlgebra k G H).X)
      (LocalModules (cosetAlgebra k K (H.subgroupOf K)).X) :=
  LocalModules.relativeCondensation (cosetAlgebra_etale k G K) (cosetExtension k h).hom
    (cosetCondensation k K) (cosetAlgebra_etale k G H) (cosetRelativeIso k h)

/-- Forgetting the `K/H` action recovers the first condensation applied
after restriction of scalars along the inclusion of coset algebras. -/
def cosetRelativeForget (h : H ≤ K) :
    (cosetRelativeCondensation k h).equiv.functor ⋙
      LocalModules.forget (cosetAlgebra k K (H.subgroupOf K)).X ≅
    LocalModules.restrictScalars (cosetExtension k h).hom ⋙
      (cosetCondensation k K).equiv.functor :=
  LocalModules.relativeCondensationForget (Z := (cosetAlgebra k K (H.subgroupOf K)).X)
    (cosetAlgebra_etale k G K) (cosetExtension k h).hom
    (cosetCondensation k K) (cosetAlgebra_etale k G H) (cosetRelativeIso k h)

/-- Condense first at `G/K`, then at the fiber `K/H`, and identify the
group of the fiber with the original subgroup. -/
def cosetCondensationInStages (h : H ≤ K) :
    LinearBraidedEquivalence k (LocalModules (cosetAlgebra k G H).X) (FDRep k H) :=
  ((cosetRelativeCondensation k h).trans (cosetCondensation k (H.subgroupOf K))).trans
    (braidedRestriction k (Subgroup.subgroupOfEquivOfLe h).symm)

end CatLib.FiniteGroupRepresentations
