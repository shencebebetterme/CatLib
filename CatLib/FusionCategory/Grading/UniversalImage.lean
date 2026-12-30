/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:03:15 +08:00
-/
module

public import CatLib.FusionCategory.Grading.HomogeneousImage
public import CatLib.FusionCategory.Grading.UniversalCharacter
public import CatLib.FusionCategory.Grading.InducedDegrees
public import Mathlib.GroupTheory.GroupExtension.Defs

/-!
# The universal grading that lifts along a dominant tensor functor

Let `F : D ⥤ C` be dominant. Its image of the universal grading of `D` is the
finest grading of `C` whose degree projections lift along `F`. Its neutral part
is generated as an additive subcategory by the simple constituents of images
of objects in the adjoint subcategory of `D`. This gives the precise obstruction
to functoriality of the universal grading group.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {k G C D : Type*} [Field k] [IsAlgClosed k] [Group G]
    [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
    [Category* D] [FusionCategory k D] [Fintype (SimpleClass D)]
    (γ : FusionGrading k C G) (F : D ⥤ C) [F.Additive] [F.Monoidal]

local notation "R" => TensorConstituents.toTensorRelation (TensorConstituents.ofFunctor k F)
local notation "u" => fusionUniversalGrading k D
local notation "v" => fusionUniversalGrading k C
local notation "U" => fusionUniversalGradingGroup k D
local notation "V" => fusionUniversalGradingGroup k C
local notation "K" => FusionGrading.degreeKernel (u) (R)
local notation "π" => QuotientGroup.mk' (K)

/-- An intrinsic version of the projection criterion, expressed in terms
of the full additive image of the adjoint subcategory. -/
theorem FusionGrading.liftsDegrees_iff_adjointImage_le :
    γ.LiftsDegrees F ↔ (R).image (adjointSubcategory ⊤) ≤ γ.component k C 1 := by
  rw [γ.liftsDegrees_iff_adjoint,← fusionUniversalGrading_neutral k D]
  constructor
  · intro h Y hy x hx
    obtain ⟨i,hi,r⟩ := hy x hx
    exact h _ hi x r
  · rintro h X hx x ⟨f,hf⟩
    obtain ⟨i,r,t⟩ := TensorConstituents.exists_simple_source k F hf
    apply (γ.component_simple_rep _ _).mp
    exact h _ (((R).image_rep _ x).mpr ⟨i,((u).component_simple_rep 1 i).mpr (hx i t),r⟩)

namespace IsDominant
variable (k) {F} (dom : IsDominant F)

omit [Fintype (SimpleClass C)] in
/-- The universal unit-lift kernel is normal even when the grading
groups are noncommutative. -/
scoped instance universalDegreeKernel_normal : (K).Normal :=
  (u).degreeKernel_normal_of_functor F (fusionUniversalGrading_faithful k D)

/-- The finest target grading that lifts along this dominant functor. -/
def imageGrading : FusionGrading k C (U ⧸ K) :=
  (u).inducedGrading (R) (TensorConstituents.surjective_of_dominant k F dom)

theorem imageGrading_degree {i : SimpleClass D} {x : SimpleClass C}
    (r : ∃ f : x.rep ⟶ F.obj i.rep, f ≠ 0) :
    (dom.imageGrading k).degree x = (π) ((u).degree i) :=
  (u).induced_degree (R) _ r

theorem imageGrading_faithful : (dom.imageGrading k).IsFaithful :=
  (u).induced_faithful (R) _ (fusionUniversalGrading_faithful k D)
    (TensorConstituents.exists_target k F)

/-- The neutral component of the image grading is the image of
the source adjoint subcategory. -/
theorem imageGrading_neutral :
    (dom.imageGrading k).component k C 1 = (R).image (adjointSubcategory ⊤) := by
  have h := (u).induced_component (R) (TensorConstituents.surjective_of_dominant k F dom) 1
  rw [map_one,fusionUniversalGrading_neutral k D] at h
  exact h

variable {k}

theorem liftsDegrees_iff_neutral_le : γ.LiftsDegrees F ↔
    (dom.imageGrading k).component k C 1 ≤ γ.component k C 1 := by
  rw [dom.imageGrading_neutral k,γ.liftsDegrees_iff_adjointImage_le]

variable (k) in
theorem imageGrading_lifts : (dom.imageGrading k).LiftsDegrees F :=
  (dom.liftsDegrees_iff_neutral_le _).mpr le_rfl

/-- Every target grading whose degree projections lift comes from
one and only one homomorphism out of the quotient group. -/
theorem liftsDegrees_iff_factors : γ.LiftsDegrees F ↔
    ∃! φ : U ⧸ K →* G, ∀ i, φ ((dom.imageGrading k).degree i) = γ.degree i :=
  (dom.liftsDegrees_iff_neutral_le γ).trans
    ((dom.imageGrading k).factor_iff_neutral_le γ (dom.imageGrading_faithful k)).symm

variable (k)

include dom in
/-- For a dominant functor, mapping the source adjoint subcategory into
the target adjoint subcategory suffices for equality of additive images. -/
theorem liftsUniversal_iff_adjointImage_eq :
    (v).LiftsDegrees F ↔ (R).image (adjointSubcategory ⊤) = adjointSubcategory ⊤ := by
  rw [dom.liftsDegrees_iff_neutral_le (v), fusionUniversalGrading_neutral k C,
    ← dom.imageGrading_neutral k]
  exact ⟨fun h => le_antisymm h ((dom.imageGrading k).adjoint_le_neutral k C), Eq.le⟩

theorem liftsUniversal_iff_injective :
    (v).LiftsDegrees F ↔ Function.Injective ((dom.imageGrading k).lift _) := by
  rw [dom.liftsUniversal_iff_adjointImage_eq k, (dom.imageGrading k).lift_injective_iff,
    dom.imageGrading_neutral k]

/-- The image grading is universal on the target exactly when the
functor preserves the adjoint subcategory. -/
theorem imageGrading_universal_iff :
    (dom.imageGrading k).IsUniversal ↔ (v).LiftsDegrees F := by
  rw [FusionGrading.IsUniversal.iff_neutral,
    and_iff_right (dom.imageGrading_faithful k), dom.imageGrading_neutral k]
  exact (dom.liftsUniversal_iff_adjointImage_eq k).symm

/-- If the functor preserves the adjoint subcategory, the target universal
group is the source universal group modulo degrees of lifts of the unit. -/
def universalQuotientEquiv (l : (v).LiftsDegrees F) : V ≃* (U ⧸ K) :=
  MulEquiv.ofBijective ((dom.imageGrading k).lift _)
    ⟨(dom.liftsUniversal_iff_injective k).mp l,
      (dom.imageGrading k).lift_surjective _ (dom.imageGrading_faithful k)⟩

theorem universalQuotientEquiv_degree (l : (v).LiftsDegrees F)
    {i : SimpleClass D} {x : SimpleClass C} (r : ∃ f : x.rep ⟶ F.obj i.rep, f ≠ 0) :
    dom.universalQuotientEquiv k l ((v).degree x) = (π) ((u).degree i) :=
  ((dom.imageGrading k).lift_degree _ x).trans (dom.imageGrading_degree k r)

variable [F.Faithful]

/-- The quotient description intertwines the map of grading groups
induced by the functor with the quotient projection. -/
theorem universalQuotientEquiv_comp (l : (v).LiftsDegrees F) :
    (dom.universalQuotientEquiv k l).toMonoidHom.comp (l.grading.lift _) = (π) := by
  apply MonoidHom.ext
  intro g
  obtain ⟨i,rfl⟩ := fusionUniversalGrading_faithful k D g
  obtain ⟨j,r⟩ := TensorConstituents.exists_target k F i
  exact (congrArg (dom.universalQuotientEquiv k l)
    ((l.grading.lift_degree _ i).trans (l.rep i j r).symm)).trans
      (dom.universalQuotientEquiv_degree k l r)

include dom in
/-- A degree lies in the kernel precisely when some simple of that
degree maps to an object containing the tensor unit. -/
theorem universalMap_ker (l : (v).LiftsDegrees F) :
    (l.grading.lift _).ker = (K) := by
  exact (MonoidHom.ker_mulEquiv_comp _ (dom.universalQuotientEquiv k l)).symm.trans
    ((congrArg MonoidHom.ker (dom.universalQuotientEquiv_comp k l)).trans
      (QuotientGroup.ker_mk' _))

/-- The exact sequence on universal grading groups of a dominant
tensor functor preserving the adjoint subcategory. -/
def universalExtension (l : (v).LiftsDegrees F) : GroupExtension (K) U V where
  inl := (K).subtype
  rightHom := l.grading.lift _
  inl_injective := Subtype.val_injective
  range_inl_eq_ker_rightHom := (K).range_subtype.trans (dom.universalMap_ker k l).symm
  rightHom_surjective := l.map_surjective dom (fusionUniversalGrading_faithful k C)

end IsDominant
end CatLib
