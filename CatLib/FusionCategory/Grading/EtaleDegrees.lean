/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:24:50 +08:00
-/
module

public import CatLib.FusionCategory.Grading.InducedWeights
public import CatLib.FusionCategory.Grading.ObjectDegrees
public import CatLib.FusionCategory.Dimension.Condensation

/-! # Degrees of a connected étale algebra

The degree support of a connected étale algebra is a finite subgroup,
normal for every faithful grading. All supported homogeneous subobjects
have equal FP dimension. The quotient grading on all right modules
computes the dimensions of every homogeneous part of the carrier.
No nondegeneracy, positivity of a ribbon structure or restriction on
the grading group is required.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsConnectedEtaleAlgebraObject
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
set_option synthInstance.maxSize 5000
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)]
    {G : Type*} [Group G] {A : C} [MonObj A]
    (ha : IsConnectedEtaleAlgebraObject k A) (γ : FusionGrading k C G)
local notation "F" => Monad.free (rightModuleMonad A)
local notation "T" => TensorConstituents.toTensorRelation (TensorConstituents.ofFunctor k (F))

/-- The subgroup of degrees of the simple summands of the algebra. -/
def degreeSupport : Subgroup G := by
  let := ha.1.1
  let := RightModules.rigid k A ha.1.2
  let := RightModules.fusion k A ha
  exact γ.degreeKernel (T)

theorem mem_degreeSupport (g : G) :
    g ∈ ha.degreeSupport γ ↔ ∃ i : SimpleClass C,
      (∃ f : i.rep ⟶ A, f ≠ 0) ∧ γ.degree i = g := by
  let := ha.1.1
  let := RightModules.rigid k A ha.1.2
  let := RightModules.fusion k A ha
  exact γ.mem_degreeKernel_iff (F) (rightModuleMonad A).adj g

theorem coe_degreeSupport : (ha.degreeSupport γ : Set G) = γ.objectDegrees A :=
  Set.ext (ha.mem_degreeSupport γ)

theorem degreeSupport_finite : Finite (ha.degreeSupport γ) := by
  change (ha.degreeSupport γ : Set G).Finite
  rw [ha.coe_degreeSupport]
  exact γ.objectDegrees_finite A

theorem degreeSupport_coarsen {H : Type*} [Group H] (p : G →* H) :
    ha.degreeSupport (γ.coarsen p) = (ha.degreeSupport γ).map p := by
  apply SetLike.coe_injective
  change (ha.degreeSupport (γ.coarsen p) : Set H) = p '' (ha.degreeSupport γ : Set G)
  rw [ha.coe_degreeSupport,ha.coe_degreeSupport,γ.objectDegrees_coarsen]

/-- A graded comparison of the underlying objects suffices to identify
the support subgroups. It need not identify the algebra structures. -/
theorem degreeSupport_map {H : Type*} [Group H] (p : G →* H)
    {l : Type*} [Field l] [IsAlgClosed l]
    {D : Type*} [Category* D] [FusionCategory l D] [BraidedCategory D] [Fintype (SimpleClass D)]
    (δ : FusionGrading l D H) (J : C ⥤ D) [J.Additive] [J.Monoidal]
    (graded : ∀ i, δ.component l D (p (γ.degree i)) (J.obj i.rep))
    {B : D} [MonObj B] (hb : IsConnectedEtaleAlgebraObject l B) (e : J.obj A ≅ B) :
    hb.degreeSupport δ = (ha.degreeSupport γ).map p := by
  apply SetLike.coe_injective
  change (hb.degreeSupport δ : Set H) = p '' (ha.degreeSupport γ : Set G)
  rw [hb.coe_degreeSupport,ha.coe_degreeSupport,← δ.objectDegrees_iso e,
    γ.objectDegrees_map p δ J graded]

theorem degreeSupport_normal (hf : γ.IsFaithful) : (ha.degreeSupport γ).Normal := by
  let := ha.1.1
  let := RightModules.rigid k A ha.1.2
  let := RightModules.fusion k A ha
  exact γ.degreeKernel_normal_of_functor (F) hf

theorem degreeSupport_mono {B : C} [MonObj B] (hb : IsConnectedEtaleAlgebraObject k B)
    (f : A ⟶ B) [Mono f] : ha.degreeSupport γ ≤ hb.degreeSupport γ := by
  change (ha.degreeSupport γ : Set G) ⊆ (hb.degreeSupport γ : Set G)
  rw [ha.coe_degreeSupport,hb.coe_degreeSupport]
  exact γ.objectDegrees_mono f

/-- The order of the degree support measures the contribution of the
neutral homogeneous subobject to the total dimension. -/
theorem fpDim_eq_card_mul_neutral :
    fusionFPDim k A =
      Nat.card (ha.degreeSupport γ) * fusionFPDim k (γ.homogeneousPart 1 A).obj := by
  let := ha.1.1
  let := RightModules.rigid k A ha.1.2
  let := RightModules.fusion k A ha
  have e := γ.adjoint_unit_fpDim (F) (rightModuleMonad A).adj
  exact e

theorem homogeneousPart_fpDim (g : G) :
    fusionFPDim k (γ.homogeneousPart g A).obj =
      if g ∈ ha.degreeSupport γ then fusionFPDim k (γ.homogeneousPart 1 A).obj else 0 := by
  let := ha.1.1
  let := RightModules.rigid k A ha.1.2
  let := RightModules.fusion k A ha
  exact γ.homogeneousPart_adjoint_unit (F) (rightModuleMonad A).adj g

include ha in
theorem one_le_neutral_fpDim : 1 ≤ fusionFPDim k (γ.homogeneousPart 1 A).obj := by
  let := ha.1.1
  let := RightModules.rigid k A ha.1.2
  let := RightModules.fusion k A ha
  exact (γ.one_le_homWeight_unit (F)).trans_eq
    (γ.homogeneousPart_adjoint (F) (rightModuleMonad A).adj (𝟙_ (RightModules A)) 1).symm

theorem card_degreeSupport_le : (Nat.card (ha.degreeSupport γ) : ℝ) ≤ fusionFPDim k A := by
  rw [ha.fpDim_eq_card_mul_neutral γ]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (ha.one_le_neutral_fpDim γ)

section Modules
variable [normal : (ha.degreeSupport γ).Normal]
local notation "D" => RightModules A
local notation "S" => TensorConstituents.surjective_of_dominant k (F) (RightModules.free_dominant (And.right (And.left ha)))

/-- The quotient grading on right modules, induced by the free module
functor. Normality of the algebra support suffices, even if some
degrees have no source objects. -/
def moduleGrading :
    letI := RightModules.fusion k A ha
    letI := SimpleClass.fintype k (D)
    FusionGrading k (D) (G ⧸ ha.degreeSupport γ) := by
  let := ha.1.1
  let := RightModules.rigid k A ha.1.2
  let := RightModules.fusion k A ha
  let := SimpleClass.fintype k (D)
  let : (γ.degreeKernel (T)).Normal := normal
  exact γ.inducedGrading (T) (S)

theorem moduleGrading_faithful (hf : γ.IsFaithful) :
    letI := RightModules.fusion k A ha
    letI := SimpleClass.fintype k (D)
    (ha.moduleGrading γ).IsFaithful := by
  let := ha.1.1
  let := RightModules.rigid k A ha.1.2
  let := RightModules.fusion k A ha
  let := SimpleClass.fintype k (D)
  let : (γ.degreeKernel (T)).Normal := normal
  exact γ.induced_faithful (T) (S) hf (TensorConstituents.exists_target k (F))

/-- Frobenius reciprocity reads the quotient degree directly from the
support of the carrier of a simple module. -/
theorem moduleDegree_iff (x : SimpleClass (D)) (g : G) :
    letI := RightModules.fusion k A ha
    letI := SimpleClass.fintype k (D)
    (ha.moduleGrading γ).degree x = QuotientGroup.mk' (ha.degreeSupport γ) g ↔
      ∃ i : SimpleClass C, (∃ f : i.rep ⟶ x.rep.A, f ≠ 0) ∧ γ.degree i = g := by
  let := ha.1.1
  let := RightModules.rigid k A ha.1.2
  let := RightModules.fusion k A ha
  let := SimpleClass.fintype k (D)
  let : (γ.degreeKernel (T)).Normal := normal
  refine (γ.induced_degree_iff (T) (S) x g).trans ?_
  exact exists_congr fun i => and_congr_left'
    (TensorConstituents.occurs_adjoint_iff k (rightModuleMonad A).adj i x)

/-- Graded version of the carrier dimension formula, valid on all
right modules and every degree of the source. -/
theorem fpDim_graded_carrier (g : G) (M : D) :
    letI := RightModules.fusion k A ha
    letI := SimpleClass.fintype k (D)
    fusionFPDim k (γ.homogeneousPart g M.A).obj =
      fusionFPDim k (γ.homogeneousPart 1 A).obj *
        fusionFPDim k ((ha.moduleGrading γ).homogeneousPart
          (QuotientGroup.mk' (ha.degreeSupport γ) g) M).obj := by
  let := ha.1.1
  let := RightModules.rigid k A ha.1.2
  let := RightModules.fusion k A ha
  let := SimpleClass.fintype k (D)
  let : (γ.degreeKernel (T)).Normal := normal
  exact γ.homogeneousPart_adjoint_induced (F) (rightModuleMonad A).adj
    (RightModules.free_dominant ha.1.2) g M

end Modules

end CatLib.IsConnectedEtaleAlgebraObject
