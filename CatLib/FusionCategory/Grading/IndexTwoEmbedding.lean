/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 03:57:14 +08:00
-/
module

public import CatLib.FusionRing.Grading.IndexTwoGrading
public import CatLib.FusionCategory.FusionGradings
public import CatLib.FusionCategory.FusionCategoryIntegrality
public import CatLib.FusionCategory.EssentialImage

/-! # An index-two tensor embedding is the neutral component of a faithful grading -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)]

theorem ClosedSimpleClasses.index_two_grading (S : ClosedSimpleClasses k C)
    (h : fusionGlobalFPDim (C:=C) k = 2*S.fpDim) :
    ∃ γ : FusionGrading k C (Multiplicative (ZMod 2)), γ.IsFaithful ∧
      γ.component k C 1 = S.property := by
  let M := univ.filter S.mem
  have mem (i) : i ∈ M ↔ S.mem i := by simp [M]
  let R := fusionBasedRingData (C:=C) k
  have dim : R.globalFPDim = 2*∑ i ∈ M, R.fpDim (R.basis i)^2 := by
    rw [← fusionGlobalFPDim_eq_basedRing,h,S.fpDim_eq_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [fusionFPDim_eq_basedRing,fusionObjectClass_rep]
    rfl
  have mul : ∀ i ∈ M, ∀ j ∈ M, ∀ l, R.coeff i j l ≠ 0 → l ∈ M := by
    intro i hi j hj l z
    apply (mem l).mpr
    apply S.mul i j l ((mem i).mp hi) ((mem j).mp hj)
    change (fusionClassBasis k).repr (fusionClassBasis k i * fusionClassBasis k j) l ≠ 0 at z
    rwa [fusionClassBasis_mul_coeff,Nat.cast_ne_zero] at z
  obtain ⟨γ,f,r⟩ := R.grading_of_index_two M (fusionClassBasis_unit k)
    ((mem _).mpr S.unit) (fun i hi => (mem _).mpr (S.dual i ((mem _).mp hi))) mul dim
  refine ⟨γ,f,?_⟩
  ext X
  exact forall_congr' fun i => imp_congr_right fun _ => (r i).trans (mem i)

theorem FusionImage.index_two_grading {D : Type*} [Category* D] [FusionCategory k D]
    (F : D ⥤ C) [F.Monoidal] [F.Additive] [F.Linear k] (ff : F.FullyFaithful)
    (h : fusionGlobalFPDim (C:=C) k = 2*fusionGlobalFPDim (C:=D) k) :
    ∃ γ : FusionGrading k C (Multiplicative (ZMod 2)), γ.IsFaithful ∧
      γ.component k C 1 = F.essImage := by
  let _ := SimpleClass.fintype k D
  obtain ⟨γ,f,e⟩ := (classes k F ff).index_two_grading (by rw [fpDim,h])
  exact ⟨γ,f,e.trans (funext fun X => propext (property k F ff X))⟩

end CatLib
