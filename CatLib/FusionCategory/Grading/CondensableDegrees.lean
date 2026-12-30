/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:01:37 +08:00
-/
module

public import CatLib.CategoryTheory.ThinSkeletonOrder
public import CatLib.FusionCategory.CondensableOrder
public import CatLib.FusionCategory.SupportedFunctor
public import CatLib.FusionCategory.Grading.EtaleDegreeIndex

/-! # Monotone graded invariants of connected étale algebras

The support subgroup and each homogeneous FP dimension increase
along algebra embeddings. The support order and the neutral weight
multiply to the total dimension.
-/

@[expose] public section
noncomputable section
namespace CatLib.CondensableAlgebraClass
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 560000
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)]
    {G : Type*} [Group G] (γ : FusionGrading k C G)

def degreeSupport : CondensableAlgebraClass k C →o Subgroup G :=
  ThinSkeleton.orderHom (fun A : (condensableAlgebras k C).FullSubcategory =>
    let ha : IsConnectedEtaleAlgebraObject k A.obj.X := A.property
    ha.degreeSupport γ) (by
      intro A B f
      have ha : IsConnectedEtaleAlgebraObject k A.obj.X := A.property
      have hb : IsConnectedEtaleAlgebraObject k B.obj.X := B.property
      let := ha.splitMono f.hom.hom hb.not_isZero
      exact ha.degreeSupport_mono γ hb f.hom.hom)

def componentWeight (g : G) : CondensableAlgebraClass k C →o ℝ :=
  ThinSkeleton.orderHom (fun A : (condensableAlgebras k C).FullSubcategory =>
    fusionFPDim k (γ.homogeneousPart g A.obj.X).obj) (by
      intro A B f
      have ha : IsConnectedEtaleAlgebraObject k A.obj.X := A.property
      have hb : IsConnectedEtaleAlgebraObject k B.obj.X := B.property
      let := ha.splitMono f.hom.hom hb.not_isZero
      exact fusionFPDim_le_of_splitMono k
        ((SupportedPart.projection (γ.homogeneousPart g)).map f.hom.hom))

variable {A : C} [MonObj A] (ha : IsConnectedEtaleAlgebraObject k A)

@[simp] theorem degreeSupport_of : degreeSupport γ (of ha) = ha.degreeSupport γ := rfl

@[simp] theorem componentWeight_of (g : G) :
    componentWeight γ g (of ha) = fusionFPDim k (γ.homogeneousPart g A).obj := rfl

variable (x : CondensableAlgebraClass k C)

theorem finite_degreeSupport : Finite (degreeSupport γ x) := by
  refine Quotient.inductionOn x ?_
  intro A
  have h : IsConnectedEtaleAlgebraObject k A.obj.X := A.property
  exact h.degreeSupport_finite γ

theorem normal_degreeSupport (hf : γ.IsFaithful) : (degreeSupport γ x).Normal := by
  refine Quotient.inductionOn x ?_
  intro A
  have h : IsConnectedEtaleAlgebraObject k A.obj.X := A.property
  exact h.degreeSupport_normal γ hf

theorem one_le_componentWeight_one : 1 ≤ componentWeight γ 1 x := by
  refine Quotient.inductionOn x ?_
  intro A
  have h : IsConnectedEtaleAlgebraObject k A.obj.X := A.property
  exact h.one_le_neutral_fpDim γ

theorem componentWeight_eq (g : G) :
    componentWeight γ g x = if g ∈ degreeSupport γ x then componentWeight γ 1 x else 0 := by
  refine Quotient.inductionOn x ?_
  intro A
  have h : IsConnectedEtaleAlgebraObject k A.obj.X := A.property
  exact h.homogeneousPart_fpDim γ g

theorem fpDim_eq_support_mul_weight :
    x.fpDim = Nat.card (degreeSupport γ x) * componentWeight γ 1 x := by
  refine Quotient.inductionOn x ?_
  intro A
  have h : IsConnectedEtaleAlgebraObject k A.obj.X := A.property
  exact h.fpDim_eq_card_mul_neutral γ

end CatLib.CondensableAlgebraClass
