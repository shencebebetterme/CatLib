/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:37:50 +08:00
-/
module

public import CatLib.FusionCategory.Grading.InsideClasses
public import CatLib.FusionCategory.Pointed.Rank
public import CatLib.FusionCategory.Pointed.InvertibleSubcategory
public import CatLib.TensorCategory.Crossed.Faithful

/-! # An adjoint dimension bound for minimal nonpointed subcategories -/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k C : Type*} [Field k] [IsAlgClosed k] [Category* C] [BraidedFusionCategory k C]
  [Fintype (SimpleClass C)]
local notation "Sub" => ClosedSimpleClasses k C

open FusionCenter
attribute [local instance] fusionCategory
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

local notation "P" => invertibles k C
variable (S : ClosedSimpleClasses k C)
set_option quotPrecheck false
local notation "U" => (fusionUniversalGrading k S.Category).neutralClasses

theorem simple_sq_le_universal (i : SimpleClass C) :
    fusionFPDim k i.rep ^ 2 ≤ (fusionUniversalGrading k C).neutralClasses.fpDim := by
  let B := fusionBasedRingData (C := C) k
  let γ := fusionUniversalGrading k C
  rw [γ.fpDim_neutralClasses, ← B.componentFPDim_eq_neutral γ
    (fusionBasedRingData_isFusion k).2 (fusionUniversalGrading_faithful k C) (γ.degree i)]
  unfold BasedRingData.componentFPDim
  apply le_trans _ (Finset.single_le_sum (f := fun j =>
    if γ.degree j = γ.degree i then B.fpDim (B.basis j) ^ 2 else 0)
    (fun j _ => by split <;> positivity) (Finset.mem_univ i))
  rw [ite_eq_left rfl,fusionFPDim_eq_basedRing,fusionObjectClass_rep]
  exact le_rfl

/-- The adjoint component of an integral nonpointed fusion subcategory
has dimension at least four, measured in the ambient category as well. -/
theorem four_le_inside [Fintype (SimpleClass S.Category)] (int : IsIntegralFusion (C := C) k) (np : ¬ S ≤ P) :
    4 ≤ (S.inside (U)).fpDim := by
  rw [inside_fpDim]
  by_contra! small
  apply np
  intro i hi
  let X : S.Category := ⟨i.rep,(S.simple_rep i).mpr hi⟩
  let : S.property.ι.PreservesMonomorphisms := S.property.preservesMonomorphisms_ι_of_isNormalEpiCategory
  let : Simple (S.property.ι.obj X) := inferInstanceAs (Simple i.rep)
  let := S.property.ι.simple_of_simple_obj X
  let := BraidedFusionCategory.ofExisting k S.Category
  have le := simple_sq_le_universal (k := k) (SimpleClass.of X)
  rw [fusionFPDim_iso k (SimpleClass.repOfIso X),S.fpDim_obj] at le
  have lt : fusionFPDim k i.rep ^ 2 < 4 := le.trans_lt small
  obtain ⟨m,hm⟩ := int i.rep
  have lo := one_le_fusionFPDim_sq k i
  rw [hm] at lo lt
  have a : (1 : ℤ) ≤ m ^ 2 := by exact_mod_cast lo
  have b : m ^ 2 < (4 : ℤ) := by exact_mod_cast lt
  apply tensorInvertible_of_fusionFPDim_sq k
  rw [hm]
  have l : -1 ≤ m := by nlinarith
  have h : m ≤ 1 := by nlinarith
  interval_cases m <;> norm_num at *

theorem four_le_adjoint (int : IsIntegralFusion (C := C) k) (np : ¬ S ≤ P) :
    4 ≤ S.adjoint.fpDim := by
  let := SimpleClass.fintype k S.Category
  exact (S.four_le_inside int np).trans (strictMono_fpDim.monotone S.inside_universal)

/-- If every proper subcategory has dimension less than four, there
cannot be any nontrivial grading of this integral nonpointed category. -/
theorem perfect_of_small_proper (int : IsIntegralFusion (C := C) k) (np : ¬ S ≤ P)
    (small : ∀ T : Sub, T < S → T.fpDim < 4) :
    ∀ X : S.Category, adjointSubcategory (⊤ : ObjectProperty S.Category) X := by
  let := SimpleClass.fintype k S.Category
  have eq : S.inside (U) = S := (S.inside_self (U)).eq_of_not_lt
    fun h => (small _ h).not_ge (S.four_le_inside int np)
  intro X
  rw [← fusionUniversalGrading_neutral k S.Category]
  apply (S.inside_iff (U) X).mp
  rw [eq]
  exact X.property

end CatLib.ClosedSimpleClasses
