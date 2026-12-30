/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:21:32 +08:00
-/
module

public import CatLib.FusionCategory.Grading.HomogeneousPart
public import CatLib.FusionCategory.Dimension.DominantWeight

/-! # The graded index and the homogeneous parts of right adjoints

The regular weight of every target simple which occurs in an image
is the sum of equal contributions over one coset. For a linear tensor
functor these contributions are the actual dimensions of homogeneous
parts of the right adjoint. In particular the dimension of the induced
unit is the number of its degrees times its neutral dimension.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {k : Type*} [Field k] [IsAlgClosed k] {C D : Type*}
    [Category* C] [Category* D] [FusionCategory k C] [FusionCategory k D]
    [Fintype (SimpleClass C)] {G : Type*} [Group G] (γ : FusionGrading k C G)

theorem degreeKernel_finite (T : TensorRelation k C D) : Finite (γ.degreeKernel T) := by
  refine Set.Finite.to_subtype ((Set.finite_range γ.degree).subset ?_)
  rintro _ ⟨i,_,rfl⟩
  exact ⟨i,rfl⟩

variable (F : C ⥤ D) [F.Additive] [F.Monoidal]
local notation "T" => TensorConstituents.toTensorRelation (TensorConstituents.ofFunctor k F)
local notation "H" => degreeKernel γ (T)

theorem homWeight_on_coset {i : SimpleClass C} {x : SimpleClass D}
    (r : (T).occurs i x) (g : G) :
    γ.homWeight F g x.rep = if (γ.degree i)⁻¹ * g ∈ H then
      γ.homWeight F 1 (𝟙_ D) * fusionFPDim k x.rep else 0 := by
  rw [← γ.degrees_iff (T) r,← γ.homWeight_pos_iff]
  split
  next p =>
    obtain ⟨j,s,rfl⟩ := (γ.homWeight_pos_iff F _ _).mp p
    exact γ.homWeight_on_lift F s
  next z => exact le_antisymm (not_lt.mp z) (γ.homWeight_nonneg F _ _)

theorem homWeight_unit (g : G) :
    γ.homWeight F g (𝟙_ D) = if g ∈ H then γ.homWeight F 1 (𝟙_ D) else 0 := by
  rw [← γ.homWeight_iso F g (fusionUnitClassRepIso k),γ.homWeight_on_coset F (T).unit,
    γ.degree_unit,inv_one,one_mul,fusionFPDim_iso k (fusionUnitClassRepIso k),
    fusionFPDim_unit,mul_one]

/-- No global finiteness hypothesis on the group of degrees is needed. -/
theorem regularHomWeight_eq_card_mul {i : SimpleClass C} {x : SimpleClass D}
    (r : (T).occurs i x) :
    regularHomWeight k F x.rep =
      Nat.card (H) * (γ.homWeight F 1 (𝟙_ D) * fusionFPDim k x.rep) := by
  let := γ.degreeKernel_finite (T)
  let := Fintype.ofFinite (H)
  have sum : regularHomWeight k F x.rep =
      ∑ h : H, γ.homWeight F (γ.degree i * h.val) x.rep := by
    simp_rw [γ.homWeight_sum]
    rw [regularHomWeight, Finset.sum_comm (s := Finset.univ (α := H))]
    apply Finset.sum_congr rfl
    intro j _
    by_cases occurs : (T).occurs j x
    · let h : H := ⟨(γ.degree i)⁻¹ * γ.degree j, (γ.degrees_iff (T) r _).mp ⟨j,occurs,rfl⟩⟩
      have unique (l : H) : γ.degree j = γ.degree i * l.val ↔ l = h := by
        rw [← inv_mul_eq_iff_eq_mul]
        exact ⟨fun e => Subtype.ext e.symm,fun e => (congrArg Subtype.val e).symm⟩
      simp [unique]
    · have z : Module.finrank k (F.obj j.rep ⟶ x.rep) = 0 := by
        rw [← simple_hom_finrank_swap k x.rep]
        exact Nat.eq_zero_of_not_pos ((TensorConstituents.occurs_iff_coeff_pos k j x).not.mp occurs)
      simp [z]
  have each (h : H) : γ.homWeight F (γ.degree i * h.val) x.rep =
      γ.homWeight F 1 (𝟙_ D) * fusionFPDim k x.rep := by
    rw [γ.homWeight_on_coset F r,inv_mul_cancel_left,ite_eq_left h.property]
  rw [sum]
  simp only [each,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]

theorem regularHomWeight_unit_eq_card_mul :
    regularHomWeight k F (𝟙_ D) = Nat.card (H) * γ.homWeight F 1 (𝟙_ D) := by
  rw [← regularHomWeight_iso k F (fusionUnitClassRepIso k),γ.regularHomWeight_eq_card_mul F (T).unit,
    fusionFPDim_iso k (fusionUnitClassRepIso k),fusionFPDim_unit,mul_one]

theorem index_eq_card_mul (dom : IsDominant F) :
    fusionGlobalFPDim (C := C) k / fusionGlobalFPDim (C := D) k =
      Nat.card (H) * γ.homWeight F 1 (𝟙_ D) :=
  (regularHomWeight_unit_eq_index k F dom).symm.trans (γ.regularHomWeight_unit_eq_card_mul F)


theorem card_degreeKernel_le_index (dom : IsDominant F) :
    (Nat.card (H) : ℝ) ≤ fusionGlobalFPDim (C := C) k / fusionGlobalFPDim (C := D) k := by
  rw [γ.index_eq_card_mul F dom]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (γ.one_le_homWeight_unit F)

section Quotient
variable [Fintype (SimpleClass D)] [(γ.degreeKernel
    (TensorConstituents.ofFunctor k F).toTensorRelation).Normal] (dom : IsDominant F)
local notation "s" => TensorConstituents.surjective_of_dominant k F dom

/-- An arbitrary target object contributes to the degree `g` weight
only through its component of degree `g` modulo the unit lifts. -/
theorem homWeight_induced (g : G) (Y : D) :
    γ.homWeight F g Y = γ.homWeight F 1 (𝟙_ D) *
      fusionFPDim k ((γ.inducedGrading (T) (s)).homogeneousPart
        (QuotientGroup.mk' (H) g) Y).obj := by
  rw [γ.homWeight_decompose,homogeneousPart_fpDim,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [γ.induced_degree_iff,← γ.homWeight_pos_iff F]
  split
  next h =>
    obtain ⟨i,r,rfl⟩ := (γ.homWeight_pos_iff F g x).mp h
    rw [γ.homWeight_on_lift F r, mul_left_comm]
  next h =>
    rw [le_antisymm (not_lt.mp h) (γ.homWeight_nonneg F _ _),mul_zero,mul_zero]

end Quotient

variable [F.Linear k] {U : D ⥤ C} (a : F ⊣ U)
include a

omit [F.Monoidal] in
theorem homogeneousPart_adjoint (Y : D) (g : G) :
    fusionFPDim k (γ.homogeneousPart g (U.obj Y)).obj = γ.homWeight F g Y := by
  rw [γ.homogeneousPart_fpDim,γ.homWeight_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [(FusionCenter.adjointHomLinearEquiv k a i.rep Y).finrank_eq,mul_comm]

theorem mem_degreeKernel_iff (g : G) :
    g ∈ H ↔ ∃ i : SimpleClass C, (∃ f : i.rep ⟶ U.obj (𝟙_ D), f ≠ 0) ∧ γ.degree i = g := by
  rw [γ.mem_degreeKernel]
  exact exists_congr fun i => and_congr_left' (TensorConstituents.occurs_unit_iff k a i)

/-- The degrees in the unit right adjoint have equal dimensions. -/
theorem homogeneousPart_adjoint_unit (g : G) :
    fusionFPDim k (γ.homogeneousPart g (U.obj (𝟙_ D))).obj =
      if g ∈ H then fusionFPDim k (γ.homogeneousPart 1 (U.obj (𝟙_ D))).obj else 0 := by
  rw [γ.homogeneousPart_adjoint F a,γ.homogeneousPart_adjoint F a,γ.homWeight_unit F g]

theorem adjoint_unit_fpDim :
    fusionFPDim k (U.obj (𝟙_ D)) =
      Nat.card (H) * fusionFPDim k (γ.homogeneousPart 1 (U.obj (𝟙_ D))).obj := by
  rw [γ.homogeneousPart_adjoint F a,← γ.regularHomWeight_unit_eq_card_mul,regularHomWeight_adjoint k a]

/-- Graded refinement of the right adjoint dimension formula on every
object, with no support or homogeneity hypothesis on the object. -/
theorem homogeneousPart_adjoint_induced [Fintype (SimpleClass D)] [(γ.degreeKernel
    (TensorConstituents.ofFunctor k F).toTensorRelation).Normal]
    (dom : IsDominant F) (g : G) (Y : D) :
    fusionFPDim k (γ.homogeneousPart g (U.obj Y)).obj =
      fusionFPDim k (γ.homogeneousPart 1 (U.obj (𝟙_ D))).obj *
      fusionFPDim k ((γ.inducedGrading (T) (TensorConstituents.surjective_of_dominant k F dom)).homogeneousPart
        (QuotientGroup.mk' (H) g) Y).obj := by
  rw [γ.homogeneousPart_adjoint F a,γ.homogeneousPart_adjoint F a,γ.homWeight_induced F dom]

end CatLib.FusionGrading
