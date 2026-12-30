/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:24:08 +08:00
-/
module

public import CatLib.FusionCategory.Grading.AdjointIndex
public import CatLib.FusionCategory.Grading.EtaleDegreeIndex
public import CatLib.TensorCategory.Functor.Equivalence.Laws

/-!
# The free module functor on homogeneous and adjoint subcategories

For a connected étale algebra `A`, the neutral restriction of the free
module functor is dominant of index `FPdim(A₁)`. In particular it is a
tensor equivalence precisely when the neutral part of the algebra is
the tensor unit. For the universal source grading an additional test
detects equality of the dimensions of the adjoint subcategories.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsConnectedEtaleAlgebraObject
open CategoryTheory MonoidalCategory Limits
open scoped Classical
attribute [local instance] FusionGrading.neutralFusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 5000

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)]
    {G : Type*} [Group G] {A : C} [MonObj A]
    (ha : IsConnectedEtaleAlgebraObject k A) (γ : FusionGrading k C G)
local notation "F" => Monad.free (rightModuleMonad A)
local notation "D" => RightModules A
local notation "T" => TensorConstituents.toTensorRelation (TensorConstituents.ofFunctor k (F))
local notation "p" => RightModules.free_dominant (And.right (And.left ha))

section
variable [normal : (ha.degreeSupport γ).Normal]

/-- The restriction of the free module functor between the neutral
components of the original and quotient gradings. -/
def freeNeutral :
    letI := RightModules.fusion k A ha
    letI := SimpleClass.fintype k (D)
    γ.Component 1 ⥤ (ha.moduleGrading γ).Component 1 := by
  let := ha.1.1
  let := RightModules.rigid k A ha.1.2
  let := RightModules.fusion k A ha
  let := SimpleClass.fintype k (D)
  let : (γ.degreeKernel (T)).Normal := normal
  exact γ.inducedNeutral (F) (p)

/-- The restricted functor inherits its tensor structure from the
free module functor. -/
@[instance_reducible] def freeNeutralMonoidal :
    letI := RightModules.fusion k A ha
    letI := SimpleClass.fintype k (D)
    (ha.freeNeutral γ).Monoidal := by
  let := ha.1.1
  let := RightModules.rigid k A ha.1.2
  let := RightModules.fusion k A ha
  let := SimpleClass.fintype k (D)
  let : (γ.degreeKernel (T)).Normal := normal
  exact inferInstanceAs (γ.inducedNeutral (F) (p)).Monoidal

theorem freeNeutral_dominant :
    letI := RightModules.fusion k A ha
    letI := SimpleClass.fintype k (D)
    IsDominant (ha.freeNeutral γ) := by
  let := ha.1.1
  let := RightModules.rigid k A ha.1.2
  let := RightModules.fusion k A ha
  let := SimpleClass.fintype k (D)
  let : (γ.degreeKernel (T)).Normal := normal
  exact γ.inducedNeutral_dominant (F) (p)

theorem freeNeutral_index :
    letI := RightModules.fusion k A ha
    letI := SimpleClass.fintype k (D)
    fusionGlobalFPDim (C := γ.Component 1) k /
        fusionGlobalFPDim (C := (ha.moduleGrading γ).Component 1) k =
      fusionFPDim k (γ.homogeneousPart 1 A).obj := by
  let := ha.1.1
  let := RightModules.rigid k A ha.1.2
  let := RightModules.fusion k A ha
  let := SimpleClass.fintype k (D)
  let : (γ.degreeKernel (T)).Normal := normal
  exact (γ.inducedNeutral_index (F) (p)).trans
    (γ.homogeneousPart_adjoint (F) (rightModuleMonad A).adj (𝟙_ (D)) 1).symm

/-- The original functor becomes an equivalence on degree one exactly
when there are no extra neutral constituents of the algebra. -/
theorem freeNeutral_isEquivalence_iff :
    letI := RightModules.fusion k A ha
    letI := SimpleClass.fintype k (D)
    (ha.freeNeutral γ).IsEquivalence ↔
      Nonempty ((γ.homogeneousPart 1 A).obj ≅ 𝟙_ C) := by
  let := ha.1.1
  let := RightModules.rigid k A ha.1.2
  let := RightModules.fusion k A ha
  let := SimpleClass.fintype k (D)
  let : (γ.degreeKernel (T)).Normal := normal
  have d : fusionGlobalFPDim (C := C) k / fusionGlobalFPDim (C := D) k = fusionFPDim k A :=
    (regularHomWeight_unit_eq_index k (F) (p)).symm.trans
      (regularHomWeight_adjoint k (rightModuleMonad A).adj _)
  exact (γ.inducedNeutral_isEquivalence_iff_index (F) (p)).trans
    ((congrArg (· = (Nat.card (ha.degreeSupport γ) : ℝ)) d).to_iff.trans
      (eq_comm.trans (ha.degreeSupport_card_eq_iff γ)))

/-- When the neutral part is trivial the two neutral fusion categories
are tensor equivalent via the restricted free module functor. -/
theorem freeNeutral_tensorEquivalent (e : Nonempty ((γ.homogeneousPart 1 A).obj ≅ 𝟙_ C)) :
    letI := RightModules.fusion k A ha
    letI := SimpleClass.fintype k (D)
    TensorCategory.IsTensorEquivalent k (γ.Component 1) ((ha.moduleGrading γ).Component 1) := by
  let := ha.1.1
  let := RightModules.rigid k A ha.1.2
  let := RightModules.fusion k A ha
  let := SimpleClass.fintype k (D)
  let : (γ.degreeKernel (T)).Normal := normal
  let E := ha.freeNeutral γ
  let : E.IsEquivalence := (ha.freeNeutral_isEquivalence_iff γ).mpr e
  exact (TensorCategory.isTensorEquivalent_iff k _ _).mpr
    ⟨E.asEquivalence,ha.freeNeutralMonoidal γ,
      inferInstanceAs (γ.inducedNeutral (F) (p)).Additive,
      inferInstanceAs ((γ.inducedNeutral (F) (p)).Linear k)⟩

end

local notation "u" => fusionUniversalGrading k C
local notation "v" => fusionUniversalGrading k (D)

/-- The universal source grading induces the universal grading on the
module category exactly when the free functor preserves the adjoint
subcategory. -/
theorem moduleGrading_universal_iff :
    letI := ha.1.1
    letI := RightModules.rigid k A ha.1.2
    letI := RightModules.fusion k A ha
    letI := SimpleClass.fintype k (D)
    letI := ha.degreeSupport_normal (u) (fusionUniversalGrading_faithful k C)
    (ha.moduleGrading (u)).IsUniversal ↔
      ∀ X : C, adjointSubcategory ⊤ X → adjointSubcategory ⊤ ((F).obj X) := by
  let := ha.1.1
  let := RightModules.rigid k A ha.1.2
  let := RightModules.fusion k A ha
  let := SimpleClass.fintype k (D)
  let := ha.degreeSupport_normal (u) (fusionUniversalGrading_faithful k C)
  exact ((p).imageGrading_universal_iff k).trans (FusionGrading.liftsUniversal_iff_adjoint k (F))

/-- Computing the two adjoint dimensions detects both universality of
the induced quotient grading and triviality of the neutral part of `A`. -/
theorem module_adjoint_dim_eq_iff :
    letI := ha.1.1
    letI := RightModules.rigid k A ha.1.2
    letI := RightModules.fusion k A ha
    letI := SimpleClass.fintype k (D)
    letI := ha.degreeSupport_normal (u) (fusionUniversalGrading_faithful k C)
    fusionGlobalFPDim (C := (u).Component 1) k =
      fusionGlobalFPDim (C := (v).Component 1) k ↔
        (ha.moduleGrading (u)).IsUniversal ∧ Nonempty (((u).homogeneousPart 1 A).obj ≅ 𝟙_ C) := by
  let := ha.1.1
  let := RightModules.rigid k A ha.1.2
  let := RightModules.fusion k A ha
  let := SimpleClass.fintype k (D)
  let n := ha.degreeSupport_normal (u) (fusionUniversalGrading_faithful k C)
  let : ((u).degreeKernel (T)).Normal := n
  exact ((p).adjoint_dim_eq_iff_weight k).trans (and_congr
    ((p).imageGrading_universal_iff k).symm
    (((u).inducedNeutral_isEquivalence_iff (F) (p)).symm.trans
      (ha.freeNeutral_isEquivalence_iff (u))))

end CatLib.IsConnectedEtaleAlgebraObject
