/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 23:05:16 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CentralSeries
public import CatLib.FusionCategory.FusionCategoryIntegrality
public import CatLib.FusionCategory.Dimension.RegularHom
public import CatLib.FusionCategory.Dimension.Subcategory

/-!
# The integral subcategory (EGNO 9.6.12–13)

A positive class of integer FP dimension cannot have a constituent of
noninteger dimension. This follows from the positive-sum lemma for based
rings. Weak integrality enters only when treating the adjoint subcategory.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)]

/-- Multiplicity is the coordinate of the class in the regular matrix realization. -/
theorem fusionObjectClass_coord (X : C) (i : SimpleClass C) :
    (fusionBasedRingData k).basis.repr (fusionObjectClass k X) i =
      (Module.finrank k (i.rep ⟶ X) : ℤ) := by
  change ((fusionClassBasis k).coord i) (∑ j : SimpleClass C, _ • fusionClassBasis k j) = _
  simp only [map_sum, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply, smul_ite, smul_zero, zsmul_one, Int.cast_id, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- Remove one copy of the simple and apply positivity to the two remaining classes. -/
theorem integral_fpDim_constituent {X : C} (h : ∃ n : ℤ, fusionFPDim k X = n)
    (i : SimpleClass C) (hi : Module.finrank k (i.rep ⟶ X) ≠ 0) :
    ∃ n : ℤ, fusionFPDim k i.rep = n := by
  let B := fusionBasedRingData (C := C) k
  let a := fusionObjectClass k X
  have pos (j : SimpleClass C) : 0 ≤ B.basis.repr (a - B.basis i) j := by
    rw [map_sub, Finsupp.sub_apply, Module.Basis.repr_self, Finsupp.single_apply]
    rw [show B.basis.repr a j = _ from fusionObjectClass_coord k X j]
    split
    · subst j
      omega
    · simp
  have hu := (fusionBasedRingData_isFusion (C := C) k).2
  have total : ∃ n : ℤ, B.fpDim (B.basis i + (a - B.basis i)) = n := by
    rw [add_sub_cancel]
    simpa only [fusionFPDim_eq_basedRing] using h
  rw [fusionFPDim_eq_basedRing, fusionObjectClass_rep]
  exact (B.integer_dimensions_of_sum hu (B.isTransitive_of_unital hu)
    (B.basis_coords_nonneg i) pos total).1

/-- The integral simples are closed under duals and under constituents of products. -/
def integralClasses (C : Type*) [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)] : ClosedSimpleClasses k C where
  mem i := ∃ n : ℤ, fusionFPDim k i.rep = n
  unit := ⟨1, by rw [fusionFPDim_iso k (fusionUnitClassRepIso k), fusionFPDim_unit, Int.cast_one]⟩
  dual i hi := by
    let e : (fusionDualClass k i).rep ≅ (i.repᘁ : C) :=
      @SimpleClass.repOfIso _ _ _ _ (simple_rightDual k i.rep)
    simpa only [fusionFPDim_iso k e, fusionFPDim_dual_rep] using hi
  mul i j l hi hj m := by
    obtain ⟨a, ha⟩ := hi
    obtain ⟨b, hb⟩ := hj
    apply integral_fpDim_constituent k (X := i.rep ⊗ j.rep) _ l m
    exact ⟨a * b, by rw [fusionFPDim_tensor, ha, hb, Int.cast_mul]⟩

/-- EGNO 9.6.13. The full fusion subcategory is cut out by the dimension
of the object itself, with no hypothesis on the global dimension. -/
theorem integralClasses_iff (X : C) :
    (integralClasses k C).property X ↔ ∃ n : ℤ, fusionFPDim k X = n := by
  constructor
  · intro h
    have term (i : SimpleClass C) : ∃ n : ℤ,
        (Module.finrank k (i.rep ⟶ X) : ℝ) * fusionFPDim k i.rep = n := by
      by_cases hz : Module.finrank k (i.rep ⟶ X) = 0
      · exact ⟨0, by simp [hz]⟩
      obtain ⟨n, hn⟩ := h i (Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero hz))
      exact ⟨(Module.finrank k (i.rep ⟶ X) : ℤ) * n, by rw [hn, Int.cast_mul, Int.cast_natCast]⟩
    choose n hn using term
    refine ⟨∑ i, n i, ?_⟩
    rw [fusionFPDim_sum_simples, Int.cast_sum]
    exact Finset.sum_congr rfl (fun i _ => hn i)
  · exact fun h i hi => integral_fpDim_constituent k h i
      (Module.finrank_pos_iff_exists_ne_zero.mpr hi).ne'

/-- EGNO 9.6.12. In the dimension grading all adjoint objects lie in
the neutral component, whose simple dimensions are multiples of √1. -/
theorem IsWeaklyIntegralFusion.adjoint_le_integral (h : IsWeaklyIntegralFusion (C := C) k) :
    adjointSubcategory ⊤ ≤ (integralClasses k C).property := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨D⟩ := (fusionBasedRingData (C := C) k).exists_dimension_grading
    (fusionBasedRingData_isFusion k).2 ⟨z, (fusionGlobalFPDim_eq_basedRing k).symm.trans hz⟩
  intro X hX i hi
  have one := FusionGrading.adjoint_le_neutral k C D.grading X hX i hi
  obtain ⟨m, _, eq⟩ := D.multiple i
  rw [one, D.neutral, Nat.cast_one, Real.sqrt_one, mul_one] at eq
  refine ⟨m, ?_⟩
  rw [fusionFPDim_eq_basedRing, fusionObjectClass_rep, Int.cast_natCast]
  exact eq

end CatLib
