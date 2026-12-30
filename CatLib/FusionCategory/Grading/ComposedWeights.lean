/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:41:32 +08:00
-/
module

public import CatLib.FusionCategory.Grading.InducedWeights
public import CatLib.FusionCategory.Grading.ComposedDegrees

/-! # Transport of regular weights through a composite

Once the first functor is dominant, only the quotient degree matters
in the second functor. The neutral weight multiplies in successive
quotients, as does the cardinality of the degree kernel.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable (k : Type*) [Field k] [IsAlgClosed k] {C D E : Type*}
    [Category* C] [Category* D] [Category* E]
    [FusionCategory k C] [FusionCategory k D] [Fintype (SimpleClass C)]
    [Fintype (SimpleClass D)]

section
variable [Preadditive E] [Linear k E] [∀ X Y : E, Module.Finite k (X ⟶ Y)]

/-- Evaluation of a composite against any source weight can be done in
two steps. Only additivity of the second functor is needed. -/
theorem weightedRegularHom_comp (F : C ⥤ D) (L : D ⥤ E) [L.Additive]
    (w : SimpleClass C → ℝ) (Y : E) :
    weightedRegularHom k (F ⋙ L) w Y = ∑ x : SimpleClass D,
      weightedRegularHom k F w x.rep * (Module.finrank k (L.obj x.rep ⟶ Y) : ℝ) := by
  unfold weightedRegularHom
  simp_rw [Functor.comp_obj,fun i : SimpleClass C => finrank_hom_from_image k L (F.obj i.rep) Y,Nat.cast_sum,Nat.cast_mul,
    Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
  rw [simple_hom_finrank_swap k x.rep]
  simp only [mul_assoc]

theorem regularHomWeight_comp_of_dominant (F : C ⥤ D) [F.Additive] [F.Monoidal]
    (L : D ⥤ E) [L.Additive] (dom : IsDominant F) (Y : E) :
    regularHomWeight k (F ⋙ L) Y = regularHomWeight k F (𝟙_ D) * regularHomWeight k L Y := by
  rw [← weightedRegularHom_one,weightedRegularHom_comp]
  unfold regularHomWeight
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [weightedRegularHom_one,regularHomWeight_of_dominant k F dom x.rep,mul_assoc]
  rfl

end

namespace FusionGrading
variable {k} [FusionCategory k E] {G : Type*} [Group G] (γ : FusionGrading k C G)
    (F : C ⥤ D) [F.Additive] [F.Monoidal] (L : D ⥤ E) [L.Additive]
    [(γ.degreeKernel (TensorConstituents.ofFunctor k F).toTensorRelation).Normal]
    (dom : IsDominant F)
local notation "R" => TensorConstituents.toTensorRelation (TensorConstituents.ofFunctor k F)
local notation "s" => TensorConstituents.surjective_of_dominant k F dom
local notation "δ" => γ.inducedGrading (R) (s)

theorem homWeight_comp (g : G) (Y : E) :
    γ.homWeight (F ⋙ L) g Y =
      γ.homWeight F 1 (𝟙_ D) * (δ).homWeight L (QuotientGroup.mk' (γ.degreeKernel (R)) g) Y := by
  rw [homWeight,weightedRegularHom_comp,(δ).homWeight_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  obtain ⟨i,r⟩ := (s) x
  have h := γ.homWeight_on_coset F r g
  rw [← γ.degrees_iff (R) r,← γ.induced_degree_iff (R) (s),homWeight] at h
  rw [h]
  split
  · exact mul_assoc _ _ _
  · simp

theorem homWeight_comp_unit :
    γ.homWeight (F ⋙ L) 1 (𝟙_ E) =
      γ.homWeight F 1 (𝟙_ D) * (δ).homWeight L 1 (𝟙_ E) := by
  rw [γ.homWeight_comp F L dom,map_one]

variable [L.Monoidal]
local notation "S" => TensorConstituents.toTensorRelation (TensorConstituents.ofFunctor k L)

theorem degreeKernel_comp_functor :
    γ.degreeKernel (TensorConstituents.ofFunctor k (F ⋙ L)).toTensorRelation =
      ((δ).degreeKernel (S)).comap (QuotientGroup.mk' (γ.degreeKernel (R))) := by
  rw [TensorConstituents.relation_comp,γ.degreeKernel_comp (R) (S) (s)]

theorem card_degreeKernel_comp_functor :
    Nat.card (γ.degreeKernel (TensorConstituents.ofFunctor k (F ⋙ L)).toTensorRelation) =
      Nat.card (γ.degreeKernel (R)) * Nat.card ((δ).degreeKernel (S)) := by
  rw [TensorConstituents.relation_comp,γ.card_degreeKernel_comp (R) (S) (s)]

end FusionGrading
end CatLib
