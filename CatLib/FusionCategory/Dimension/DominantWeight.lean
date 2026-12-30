/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:14:17 +08:00
-/
module

public import CatLib.FusionCategory.Grading.ComponentWeight
public import CatLib.FusionCategory.Dimension.TensorAdjunction
public import CatLib.FusionCategory.Pointed.Rank

/-! # The index of a dominant tensor functor

The FP-weighted multiplicity of a target object scales with its FP
dimension. Applied to a right adjoint this computes the exact index
by evaluating just once, on the tensor unit.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [FusionCategory k D] (F : C ⥤ D) [F.Additive] [F.Monoidal]

private def unitGrading (C : Type*) [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)] : FusionGrading k C Unit :=
  ⟨fun _ => 1,fun _ _ _ _ => (one_mul _).symm⟩

theorem one_le_regularHomWeight_unit [Fintype (SimpleClass C)] :
    1 ≤ regularHomWeight k F (𝟙_ D) := by
  simpa [unitGrading,FusionGrading.homWeight] using (unitGrading k C).one_le_homWeight_unit F

/-- Dominance makes the regular weight proportional on the whole
target, including nonsimple objects. -/
theorem regularHomWeight_of_dominant [Fintype (SimpleClass C)] (dom : IsDominant F) (Y : D) :
    regularHomWeight k F Y = regularHomWeight k F (𝟙_ D) * fusionFPDim k Y := by
  let := SimpleClass.fintype k D
  let γ := unitGrading k C
  have w (X : D) : γ.homWeight F 1 X = regularHomWeight k F X := by
    simp [γ,unitGrading,FusionGrading.homWeight]
  rw [← w,← w,γ.homWeight_decompose,fusionFPDim_sum_simples,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  obtain ⟨i,r⟩ := TensorConstituents.surjective_of_dominant k F dom x
  have e : γ.homWeight F 1 x.rep = γ.homWeight F 1 (𝟙_ D) * fusionFPDim k x.rep :=
    γ.homWeight_on_lift F r
  rw [e,mul_left_comm]

/-- The index identity works for every additive dominant tensor
functor, without assuming linearity or choosing an adjoint. -/
theorem globalFPDim_mul_regularWeight [Fintype (SimpleClass C)] (dom : IsDominant F) :
    fusionGlobalFPDim (C := D) k * regularHomWeight k F (𝟙_ D) =
      fusionGlobalFPDim (C := C) k := by
  let := SimpleClass.fintype k D
  rw [fusionGlobalFPDim_regular_sum k F,
    fusionGlobalFPDim_numbering k (Equiv.refl (SimpleClass D)),Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [regularHomWeight_of_dominant k F dom j.rep,Equiv.refl_apply,sq,mul_assoc,mul_comm _ (regularHomWeight _ _ _)]

/-- The weight at the unit computes the numerical index. -/
theorem regularHomWeight_unit_eq_index [Fintype (SimpleClass C)] (dom : IsDominant F) :
    regularHomWeight k F (𝟙_ D) =
      fusionGlobalFPDim (C := C) k / fusionGlobalFPDim (C := D) k := by
  apply (eq_div_iff (lt_of_lt_of_le zero_lt_one (one_le_fusionGlobalFPDim k D)).ne').mpr
  rw [mul_comm,globalFPDim_mul_regularWeight k F dom]

end CatLib
