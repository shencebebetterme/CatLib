/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 11:57:10 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.IntegralSubcategory
public import Mathlib.GroupTheory.Commutator.Basic

/-! # Integral homogeneous simples in a weakly integral category -/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory
open scoped Classical commutatorElement
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable {k C G : Type*} [Field k] [IsAlgClosed k] [Category* C] [FusionCategory k C]
  [Fintype (SimpleClass C)] [Group G] (γ : FusionGrading k C G)

theorem integral_constituent {X : C} {g : G} (hx : γ.component k C g X)
    (pos : 0 < fusionFPDim k X) (int : ∃ n : ℤ, fusionFPDim k X = n) :
    ∃ i : SimpleClass C, γ.degree i = g ∧ (integralClasses k C).mem i := by
  obtain ⟨i,h⟩ : ∃ i : SimpleClass C, Module.finrank k (i.rep ⟶ X) ≠ 0 := by
    by_contra! z
    rw [fusionFPDim_sum_simples] at pos
    simp [z] at pos
  exact ⟨i,hx i (Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero h)),
    integral_fpDim_constituent k int i h⟩

/-- The degrees admitting a simple object of integral dimension. -/
def integralSupport : Subgroup G where
  carrier g := ∃ i : SimpleClass C, γ.degree i = g ∧ (integralClasses k C).mem i
  one_mem' := ⟨_,γ.degree_unit,(integralClasses k C).unit⟩
  mul_mem' := by
    rintro _ _ ⟨i,rfl,a,ha⟩ ⟨j,rfl,b,hb⟩
    apply γ.integral_constituent (γ.tensor_support
      ((γ.component_simple_rep _ i).mpr rfl) ((γ.component_simple_rep _ j).mpr rfl))
    · rw [fusionFPDim_tensor]
      exact mul_pos (fusionFPDim_rep_pos k i) (fusionFPDim_rep_pos k j)
    · exact ⟨a*b,by rw [fusionFPDim_tensor,ha,hb,Int.cast_mul]⟩
  inv_mem' := by
    rintro _ ⟨i,rfl,a,ha⟩
    apply γ.integral_constituent (γ.rightDual_support ((γ.component_simple_rep _ i).mpr rfl))
    · rw [fusionFPDim_dual_rep]
      exact fusionFPDim_rep_pos k i
    · exact ⟨a,by rw [fusionFPDim_dual_rep,ha]⟩

theorem square_mem_integralSupport (hf : Function.Surjective γ.degree)
    (w : IsWeaklyIntegralFusion (C := C) k) (g : G) : g^2 ∈ γ.integralSupport := by
  obtain ⟨i,rfl⟩ := hf g
  obtain ⟨n,_,hn⟩ := w.simple_fpDim_sqrt k i.rep
  rw [pow_two]
  have hi := (γ.component_simple_rep _ i).mpr rfl
  apply γ.integral_constituent (γ.tensor_support hi hi)
  · rw [fusionFPDim_tensor]
    exact mul_pos (fusionFPDim_rep_pos k i) (fusionFPDim_rep_pos k i)
  · exact ⟨n,by rw [fusionFPDim_tensor,hn,← pow_two,Real.sq_sqrt (Nat.cast_nonneg _),Int.cast_natCast]⟩

/-- In any faithful grading the integral part meets all components
of degrees in the derived subgroup. -/
theorem commutator_le_integralSupport (hf : Function.Surjective γ.degree)
    (w : IsWeaklyIntegralFusion (C := C) k) : commutator G ≤ γ.integralSupport := by
  apply Subgroup.commutator_le.mpr
  intro x _ y _
  have sq := γ.square_mem_integralSupport hf w
  rw [show ⁅x,y⁆ = x^2 * (x⁻¹*y)^2 * (y⁻¹)^2 by rw [commutatorElement_def,pow_two,pow_two,pow_two]; group]
  exact γ.integralSupport.mul_mem (γ.integralSupport.mul_mem (sq _) (sq _)) (sq _)

end CatLib.FusionGrading
