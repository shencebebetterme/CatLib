/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 14:46:30 +08:00
-/
import papers.P20261216_Burciu_Palcoux_SmallIndices.Main

/-! Client checks for the index results of Hexagon 2612.02929. -/

open CategoryTheory MonoidalCategory Limits CatLib CatLib.Frobenius

#print axioms Local.proposition10_1
#print axioms Local.right_coset
#print axioms LocalBlock.restricted_transport_of_column
#print axioms doubleCoset_product_index
#print axioms index_of_semisimple_regular

example : VerlindeFundamentals := verlindeFundamentals

example : CyclotomicHouseWellOrdering := cyclotomicHouseWellOrdering

example {s : Set ℝ} (sub : s ⊆ indexValues) :
    s.IsWF ∧ (closure s).Countable ∧ IsNowhereDense (closure s) :=
  corollary12_2 sub

example (n : ℕ) (hn : 3 ≤ n) :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : FusionCategory ℂ C),
      RealizedOverUnit C (4 * Real.cos (Real.pi / n) ^ 2) :=
  theorem12_1_realization n hn

example (n : ℕ) (hn : 3 ≤ n) :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : FusionCategory ℂ C)
      (_ : Fintype (SimpleClass C)) (X : C), Simple X ∧
        let V := ClosedSimpleClasses.trivial (C := C) ℂ
        Local.fpMass (Local.doubleCoset V V X) / V.fpDim = 4 * Real.cos (Real.pi / n) ^ 2 :=
  Local.corollary10_6_realization n hn

section
variable {C : Type*} [Category.{0} C] [FusionCategory ℂ C]

-- No pivotal, spherical, unitary or geometric hypotheses.
example {A B : C} [MonObj A] [MonObj B] [ComonObj A] [ComonObj B]
    (f : B ⟶ A) [IsMonHom f] [Mono f]
    (a : Module.finrank ℂ (𝟙_ C ⟶ A) = 1) (b : Module.finrank ℂ (𝟙_ C ⟶ B) = 1)
    (ha : IsFrobeniusAlgebraObject A) (hb : IsFrobeniusAlgebraObject B)
    (small : fusionFPDim ℂ A / fusionFPDim ℂ B < 4) :
    ∃ n : ℕ, 3 ≤ n ∧ fusionFPDim ℂ A / fusionFPDim ℂ B = 4 * Real.cos (Real.pi / n) ^ 2 :=
  (theorem12_1 f a b ha hb).resolve_right small.not_ge

variable [Fintype (SimpleClass C)]

example (D E : ClosedSimpleClasses ℂ C) (X : C) [Simple X] :
    IsIntegral ℤ (Local.fpMass (Local.doubleCoset D E X) / E.fpDim) :=
  (Local.corollary10_6_fp D E X E (.inr rfl)).1

example (E : ClosedSimpleClasses ℂ C) (h : 4 < E.fpIndex) (k : E.fpIndex < 5) :
    E.fpIndex = 3 + Real.sqrt 3 := by
  have ne : E ≠ ⊤ := fun e => by linarith [E.fpIndex_eq_one_iff.mpr e]
  exact IndexDivisors.exceptional (Local.fpIndex_sub_one_mem E ne).1 h k (Local.fpIndex_isDNumber E)
end

-- The categorical statement must work for either denominator, without an induction input.
example {C : Type 1} [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (D E H : ClosedSimpleClasses ℂ C) (h : H = D ∨ H = E) (X : C) [Simple X] :
    IsIntegral ℤ (Local.categoricalMass (Local.doubleCoset D E X) / H.categoricalDim) :=
  (Local.corollary10_6 D E X H h).1

-- Construct the functor from an arbitrary module action and generator.
set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxSize 4096 in
example {C M : Type 1} [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    [Category.{0} M] [Abelian M] [Linear ℂ M] [FiniteAbelianCategory ℂ M]
    [MonoidalLeftAction C M] [LinearModuleCategory C M ℂ] [Fintype (SimpleClass M)]
    (E : ClosedSimpleClasses ℂ C)
    (irr : IsIndecomposableSemisimpleAction (C := C) (M := M))
    (ss : ∀ m : M, IsFiniteSemisimple m) (J : M) [Simple J] :
    ∃ R : Linking.Induction E (TwoCategory.ModCat.of ℂ C M ss) J
        (ModuleInternalHom.fusionObject (C := C) ℂ J J),
      Simple R.G ∧ R.link.tgt.componentMass E J / E.categoricalDim = R.factor ∧
      R.factor ≠ 0 ∧ IsIntegral ℤ R.factor := by
  obtain ⟨R,s,h,nz,int,_⟩ := Local.proposition10_3 E irr ss J
  exact ⟨R,s,h,nz,int⟩

#print axioms Local.proposition10_3
#print axioms Linking.Induction.equation10_6
#print axioms Linking.Induction.equation10_6_integral
#print axioms Linking.Induction.restriction_equivalence
#print axioms Linking.Induction.corollary10_4
#print axioms Local.corollary10_6
#print axioms Local.categoricalContribution_factor
#print axioms Local.categoricalIndex_eq_component_sum
#print axioms Local.corollary10_4
#print axioms Local.corollary10_4_sum
#print axioms Local.component_count_bound
#print axioms Local.fpIndex_eq_count_iff
#print axioms Local.corollary10_6_fp
#print axioms verlindeFundamentals
#print axioms Local.corollary10_6_realization
#print axioms Local.corollary10_7_mass
#print axioms Local.corollary10_7_simple
#print axioms Local.corollary10_7_simple_of_references
#print axioms Local.corollary10_7_intersection
#print axioms Local.corollary10_7_dNumber
#print axioms LocalBlock.small_end
#print axioms Linking.proposition10_8
#print axioms Local.proposition10_8
#print axioms Local.proposition10_8_doubleCoset
#print axioms Local.corollary10_9_categorical
#print axioms Local.corollary10_9_fp
#print axioms Local.corollary10_9_fp_iff
#print axioms RestrictionIndex.spectrum
#print axioms theorem12_1
#print axioms realizedOverUnit_of_simple
#print axioms theorem12_1_realization
#print axioms frobenius_index_mem
#print axioms normalizedMass_sum_mem
#print axioms CyclotomicMean.bounded_length
#print axioms cyclotomicHouseWellOrdering
#print axioms indexValues_isWF
#print axioms corollary12_2
