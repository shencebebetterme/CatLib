/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 04:01:02 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.ColumnEquality
public import CatLib.FusionCategory.Grading.IndexTwoEmbedding
public import CatLib.FusionCategory.GradedComponents

/-! # Determining a component by tensoring its smallest simple with a neutral simple -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "d" => (fun i : I => fusionFPDim k (SimpleClass.rep i))
namespace FusionGrading
variable {k} {G : Type*} [Group G] [DecidableEq G] (γ : FusionGrading k C G)
local notation "R" => fusionBasedRingData (C:=C) k

theorem component_sum [Fintype G] (hf : γ.IsFaithful) (g : G) :
    fusionGlobalFPDim (C:=C) k = (Fintype.card G:ℝ) *
      ∑ i ∈ univ.filter (fun i => γ.degree i = g), d i ^ 2 := by
  rw [fusionGlobalFPDim_eq_basedRing,
    (R).globalFPDim_eq_card_mul_neutral γ (fusionBasedRingData_isFusion k).2 hf,
    ← (R).componentFPDim_eq_neutral γ (fusionBasedRingData_isFusion k).2 hf g,
    BasedRingData.componentFPDim,sum_filter]
  congr 1
  apply sum_congr rfl
  intro i _
  dsimp only
  rw [fusionFPDim_eq_basedRing,fusionObjectClass_rep]
  congr! 1

/-- The equality case where the squared dimensions remaining after removing m
are precisely the square of the dimension of x. -/
theorem small_column (m x : SimpleClass C) (neutral : γ.degree x = 1)
    (h : ∑ i ∈ univ.filter (fun i => γ.degree i = γ.degree m), d i ^ 2 =
      d m ^ 2 + d x ^ 2) (sm : d m < 2) (large : d m ^ 2 < d x) :
    let S := (univ.filter (fun i => γ.degree i = γ.degree m)).erase m
    (S.card:ℝ) = d m ^ 2 ∧
      ∀ i ∈ S, fusionMultiplicity k m.rep x.rep i.rep = 1 ∧ d i = d x / d m := by
  let T := univ.filter (fun i => γ.degree i = γ.degree m)
  let S := T.erase m
  have size : ∑ i ∈ S, d i ^ 2 = d x ^ 2 := by
    have t := add_sum_erase T (fun i => d i ^ 2) (show m ∈ T by simp [T])
    exact add_left_cancel (t.trans h)
  have support (l) (z : realFusionMatrix k m l x ≠ 0) : l ∈ S := by
    change (fusionMultiplicity k m.rep x.rep l.rep : ℝ) ≠ 0 at z
    rw [Nat.cast_ne_zero] at z
    refine mem_erase.mpr ⟨?_,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    · intro e
      subst l
      have b := realFusionMatrix_bound k m x m
      have a : 1 ≤ realFusionMatrix k m m x :=
        Nat.one_le_cast.mpr (Nat.pos_of_ne_zero z)
      exact large.not_ge (by rw [sq]; exact
        (le_mul_of_one_le_left (fusionFPDim_rep_pos k x).le a).trans b)
    · rw [← mul_one (γ.degree m),← neutral]
      apply γ.mul_degree
      change (fusionClassBasis k).repr (fusionClassBasis k m * fusionClassBasis k x) l ≠ 0
      rwa [fusionClassBasis_mul_coeff,Nat.cast_ne_zero]
  have eq := column_multiplicity_one k m x S support size sm
  refine ⟨?_,eq⟩
  have c : ∑ i ∈ S, d i ^ 2 = ∑ _i ∈ S, (d x / d m) ^ 2 :=
    sum_congr rfl fun i hi => congrArg (· ^ 2) (eq i hi).2
  rw [size,sum_const,nsmul_eq_mul,div_pow] at c
  have hm := fusionFPDim_rep_pos k m
  have hx := fusionFPDim_rep_pos k x
  change (S.card:ℝ) = _
  field_simp at c
  nlinarith

end FusionGrading
end CatLib
