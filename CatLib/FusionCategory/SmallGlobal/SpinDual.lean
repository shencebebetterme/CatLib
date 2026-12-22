/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 20:35:19 +08:00
-/
module

public import CatLib.FusionCategory.SmallGlobal.ModularEight
public import CatLib.FusionCategory.Fermionic.SuperCenter
public import CatLib.FusionCategory.Fermionic.Duality
public import CatLib.FusionCategory.Grading.CyclicDegrees
public import CatLib.FusionCategory.SuperWitt.PointedFactorization

/-! # Self-duality of the two spin objects in dimension eight -/

@[expose] public section
noncomputable section
namespace CatLib.SmallGlobal
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses DeligneTensorProduct
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
attribute [local instance] ClosedSimpleClasses.fusionCategory Abelian.hasFiniteBiproducts
  fusionProductCategory productBraiding
variable {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
local notation "γ" => fusionUniversalGrading ℂ C
local notation "T" => invertibles ℂ C
variable {r : RibbonStructure C} (B : Fermionic.Sector r)

include B in
theorem spin_dual (val : fusionGlobalFPDim (C := C) ℂ = 8)
    (h : HasGeneralizedTambaraYamagamiRules C) (i : L)
    (d : fusionFPDim ℂ i.rep ^ 2 = 2) : fusionDualClass ℂ i = i := by
  have pt := h.global_eq_twice_pointed ℂ
  rw [val] at pt
  have four : (T).fpDim = 4 := by linarith
  rw [fpDim_eq_sum] at four
  have total := fusionGlobalFPDim_numbering ℂ (Equiv.refl L)
  simp only [Equiv.refl_apply,val] at total
  let f (j : L) := fusionFPDim ℂ j.rep ^ 2
  have mass := Finset.sum_filter_add_sum_filter_not Finset.univ (T).mem f
  unfold f at mass
  rw [four,← total] at mass
  let x := B.flip i
  let y := fusionDualClass ℂ i
  have dx : f x = 2 := by
    unfold f x
    rw [fusionFPDim_iso ℂ (B.rep i),fusionFPDim_tensor,
      fusionFPDim_rep_of_invertible ℂ B.f B.fermion.invertible,one_mul,d]
  have dy : f y = 2 := by exact (congrArg (· ^ 2) (fpDim_dualClass ℂ i)).trans d
  have sub (j : L) (hj : f j = 2) : j ∈ Finset.univ.filter (fun j => ¬ (T).mem j) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun e => ?_⟩
    unfold f at hj
    rw [fusionFPDim_rep_of_invertible ℂ j e] at hj
    norm_num at hj
  by_contra ne
  have nd : y ∉ ({x,i} : Finset L) := by simp [y,x,B.dual_ne_flip,ne]
  have le := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.insert_subset (sub y dy) (Finset.insert_subset (sub x dx)
      (Finset.singleton_subset_iff.mpr (sub i d))))
    (f := f) (fun _ _ _ => sq_nonneg _)
  rw [Finset.sum_insert nd, Finset.sum_pair (B.free i),dy,dx,show f i = 2 from d] at le
  unfold f at le
  linarith

/-- The neutral component and a self-dual spin object form a fusion subcategory. -/
theorem spin_subcategory (h : HasGeneralizedTambaraYamagamiRules C) (i : L)
    (ni : ¬ IsTensorInvertible i.rep) (sd : fusionDualClass ℂ i = i) :
    ∃ S : ClosedSimpleClasses ℂ C, ∀ j, S.mem j ↔ (γ).degree j = 1 ∨ j = i := by
  have sq := (γ).mul_degree _ _ _ ((fusion_coeff_ne_zero_iff ℂ _ _ _).mpr
    (CyclicDegrees.unit_in_product ℂ i))
  rw [sd,(γ).degree_unit] at sq
  refine ⟨⟨fun j => (γ).degree j = 1 ∨ j = i, .inl (γ).degree_unit, ?_, ?_⟩, fun _ => Iff.rfl⟩
  · rintro j (hj|rfl)
    · exact Or.inl ((γ).neutralClasses.dual j hj)
    exact Or.inr sd
  intro a b c ha hb occ
  have e := (γ).mul_degree a b c ((fusion_coeff_ne_zero_iff ℂ _ _ _).mpr
    (Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero occ)))
  rcases ha with ha|rfl <;> rcases hb with hb|rfl
  · exact Or.inl (by rw [e,ha,hb,one_mul])
  · exact Or.inr (h.eq_of_degree_eq ℂ ni (by rw [e,ha,one_mul])).symm
  · exact Or.inr (h.eq_of_degree_eq ℂ ni (by rw [e,hb,mul_one])).symm
  exact Or.inl (by rw [e,← sq])

end CatLib.SmallGlobal
