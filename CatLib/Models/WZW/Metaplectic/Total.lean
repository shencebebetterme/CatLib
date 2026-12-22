/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 18:37:47 +08:00
-/
module

public import CatLib.Models.WZW.Metaplectic.Links
public import CatLib.FusionCategory.Dimension.IntegralSubcategory
public import CatLib.FusionCategory.Dimension.MoritaIntegrality

/-! # Global dimension from spin parity and integrality from the simple field -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.Metaplectic
open CategoryTheory DynkinType Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000

variable {t : DynkinType} {k m : ℕ}
local notation "L" => Weight t k
local notation "O" => Weight.vacuum t k
local notation "χ" => characterBasis t k

open Corner IntermediateField
variable {a : Weight t 1}

theorem orthogonal (h : Integral a) (ne : O ≠ along a k) :
    ∑ x : L, value a x * (x.qdim : ℂ)^2 = 0 := by
  let s := t.normalizedS k O O
  have n : s ≠ 0 := t.normalizedS_vacuum_ne_zero k O
  have e := congrFun (congrFun (t.normalizedS_square k) O) (along a k)
  rw [pow_two, Matrix.mul_apply] at e
  apply mul_left_cancel₀ (pow_ne_zero 2 n)
  rw [mul_zero,mul_sum]
  refine Eq.trans ?_ (e.trans ?_)
  · refine sum_congr rfl fun x _ => ?_
    have u := Corner.character h x
    rw [character_alcove,div_eq_iff (normalizedS_vacuum_ne_zero _ _ _)] at u
    rw [u,normalizedS_vacuum_qdim _ _ x,normalizedS_vacuum_qdim _ _ (along a k),Corner.qdim h,Complex.ofReal_one]
    unfold value s
    ring
  simp [Equiv.Perm.permMatrix,Equiv.toPEquiv_apply,ne]

theorem total_of_parity {I : Type} [Fintype I] (f : I ↪ L)
    (h : Integral a) (ne : O ≠ along a k)
    (p : ∀ x : L, value a x = 1 ∨ value a x = -1)
    (e : ∀ x : L, value a x = 1 ↔ x ∈ Set.range f) :
    fusionGlobalFPDim (C := W t k) ℂ = 2 * ∑ i, (f i).qdim ^ 2 := by
  have d (x : L) : ((x.qdim : ℂ)^2 + value a x * (x.qdim : ℂ)^2) =
      if x ∈ univ.image f then 2 * (x.qdim : ℂ)^2 else 0 := by
    have r : x ∈ univ.image f ↔ value a x = 1 := by simp [e,Set.mem_range]
    rw [if_congr r rfl rfl]
    rcases p x with u|u <;> rw [u] <;> norm_num; ring
  have eq := sum_congr (s₁ := univ) rfl (fun x _ => d x)
  rw [sum_add_distrib,orthogonal h ne,add_zero,← sum_filter] at eq
  rw [show univ.filter (fun x => x ∈ univ.image f) = univ.image f by ext; simp,
    sum_image f.injective.injOn,← mul_sum] at eq
  rw [fusionGlobalFPDim_numbering ℂ (quantumModel t k).labels]
  simp_rw [quantumModel_fpDim]
  exact_mod_cast eq

theorem integral [Fintype (SimpleClass (W t k))]
    (h : (fusionBasedRingData (C := W t k) ℂ).simpleFPField = ⊥) :
    IsIntegralFusion (C := W t k) ℂ := by
  intro X
  apply (integralClasses_iff ℂ X).mp
  intro i _
  obtain ⟨a,rfl⟩ := (quantumModel t k).labels.surjective i
  have r := (simple_le_iff _).mp h.le a
  obtain ⟨q,hq⟩ := IntermediateField.mem_bot.mp r
  apply integral_fpDim_of_rat ℂ q
  rw [quantumModel_fpDim]
  apply Complex.ofReal_injective
  simpa using hq.symm

end CatLib.WZW.Metaplectic
