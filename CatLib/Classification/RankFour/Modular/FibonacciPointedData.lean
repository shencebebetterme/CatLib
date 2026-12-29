/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:17:51 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.RibbonPreservation
public import CatLib.FusionCategory.Fibonacci.PointedComparison
public import CatLib.FusionCategory.Fibonacci.PointedTwists
public import CatLib.Modular.Transitive.Row
public import CatLib.Modular.BalancedComparison
public import CatLib.Classification.Modular.DataLift

/-! # A dimension sign and two twists for Fibonacci times C₂

The sign of the invertible object chooses the ribbon lift of each
braiding. Together with the twists of the two factors it recovers both
modular matrices and hence the ribbon equivalence class.
-/

@[expose] public section
noncomputable section
namespace CatLib.Fibonacci.PointedFactors
open CategoryTheory FusionCenter ClosedSimpleClasses
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
  BraidedFusionCategory.ofExisting
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000
variable {C D : Type*} [Category* C] [Category* D] [BraidedFusionCategory ℂ C]
    [BraidedFusionCategory ℂ D] (P : PointedFactors C) (Q : PointedFactors D)
    (r : RibbonStructure C) (s : RibbonStructure D)

/-- The dimension of the unique nontrivial invertible is a sign. -/
theorem pointed_dimension_sq : ribbonSimpleDimension r (P.index 1) ^ 2 = 1 := by
  have h : ∀ k, RankFour.Model.fibonacciTimesC2.table 1 1 k = if k = 0 then 1 else 0 := by
    decide
  rw [sq,numbered_dimension_mul P.index P.table]
  simp only [h,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,P.unit]
  exact ribbonDimension_vacuum_over ℂ r

theorem mixed_dimension : ribbonSimpleDimension r (P.index 2) =
    ribbonSimpleDimension r (P.index 1) * ribbonSimpleDimension r (P.index 3) := by
  have h : ∀ k, RankFour.Model.fibonacciTimesC2.table 1 3 k = if k = 2 then 1 else 0 := by
    decide
  rw [numbered_dimension_mul P.index P.table]
  simp [h]

private theorem dimension_three (t :
    twistScalar ℂ r (P.index 3) = twistScalar ℂ s (Q.index 3)) :
    ribbonSimpleDimension r (P.index 3) = ribbonSimpleDimension s (Q.index 3) := by
  let := Fintype.ofEquiv _ P.index
  let := Fintype.ofEquiv _ Q.index
  let u := (P.factor 1).restrictRibbon r
  let v := (Q.factor 1).restrictRibbon s
  have a := Transitive.factor_twist r (P.factor 1) (P.labels 1 1)
  have b := Transitive.factor_twist s (Q.factor 1) (Q.labels 1 1)
  rw [P.label] at a
  rw [Q.label] at b
  have eq : twistScalar ℂ u (P.fibonacci.label 1) = twistScalar ℂ v (Q.fibonacci.label 1) :=
    a.symm.trans (t.trans b)
  obtain ⟨E,h⟩ := (RibbonStructure.equivalentOver_iff_isRibbonEquivalent ℂ u v).mpr
    ((P.fibonacci.ribbon_iff Q.fibonacci u v).mpr eq)
  have p := (E.preservesTwist_iff_dimensions u v).mp h (P.fibonacci.label 1)
  rw [← P.fibonacci.generator_map Q.fibonacci E.equiv] at p
  have x := Transitive.factor_dim r (P.factor 1) (P.labels 1 1)
  have y := Transitive.factor_dim s (Q.factor 1) (Q.labels 1 1)
  rw [P.label] at x
  rw [Q.label] at y
  exact x.symm.trans (p.trans y)

private theorem dimensions (d :
    ribbonSimpleDimension r (P.index 1) = ribbonSimpleDimension s (Q.index 1))
    (t : twistScalar ℂ r (P.index 3) = twistScalar ℂ s (Q.index 3)) (i : Fin 4) :
    ribbonSimpleDimension r (P.index i) = ribbonSimpleDimension s (Q.index i) := by
  have v := P.dimension_three Q r s t
  fin_cases i
  · exact (congrArg (ribbonSimpleDimension r) P.unit).trans
      ((ribbonDimension_vacuum_over ℂ r).trans
        ((ribbonDimension_vacuum_over ℂ s).symm.trans
          (congrArg (ribbonSimpleDimension s) Q.unit.symm)))
  · exact d
  · exact (P.mixed_dimension r).trans ((congrArg₂ (· * ·) d v).trans (Q.mixed_dimension s).symm)
  · exact v

theorem ribbon_iff_braided_sign :
    r.EquivalentOver ℂ s ↔ Nonempty (LinearBraidedEquivalence ℂ C D) ∧
      ribbonSimpleDimension r (P.index 1) = ribbonSimpleDimension s (Q.index 1) := by
  constructor
  · rintro ⟨E,h⟩
    have a := (E.preservesTwist_iff_dimensions r s).mp h (P.index 1)
    exact ⟨⟨E⟩,a.trans (congrArg (ribbonSimpleDimension s)
      (P.labels_fixed Q (FusionRulesEquiv.ofEquivalence ℂ E.equiv) 1))⟩
  · rintro ⟨⟨E⟩,d⟩
    let := Fintype.ofEquiv _ P.index
    let := Fintype.ofEquiv _ Q.index
    have e := P.braided_factor Q ((TensorCategory.isBraidedEquivalent_iff_nonempty ℂ C D).mpr
      ⟨E⟩) 1
    have a := Transitive.factor_twist r (P.factor 1) (P.labels 1 1)
    have b := Transitive.factor_twist s (Q.factor 1) (Q.labels 1 1)
    rw [P.label] at a
    rw [Q.label] at b
    have t : twistScalar ℂ r (P.index 3) = twistScalar ℂ s (Q.index 3) :=
      a.trans ((P.fibonacci.twist_eq Q.fibonacci ((P.factor 1).restrictRibbon r)
        ((Q.factor 1).restrictRibbon s) e).trans b.symm)
    refine ⟨E,(E.preservesTwist_iff_dimensions r s).mpr ?_⟩
    intro i
    obtain ⟨i,rfl⟩ := P.index.surjective i
    exact (P.dimensions Q r s d t i).trans (congrArg (ribbonSimpleDimension s)
      (P.labels_fixed Q (FusionRulesEquiv.ofEquivalence ℂ E.equiv) i).symm)

/-- The product of the two generator twists has order twenty. -/
theorem mixed_twist_primitive (hm : r.IsModular ℂ) :
    IsPrimitiveRoot (twistScalar ℂ r (P.index 2)) 20 := by
  have c : orderOf (twistScalar ℂ r (P.index 1)) = 4 := by
    refine orderOf_eq_prime_pow (n := 1) (p := 2) ?_ ?_
    · change twistScalar ℂ r (P.index 1) ^ 2 ≠ 1
      rw [P.twist_pointed r hm]
      norm_num
    · change twistScalar ℂ r (P.index 1) ^ (2*2) = 1
      rw [pow_mul,P.twist_pointed r hm,neg_one_sq]
  have f := IsPrimitiveRoot.iff_orderOf.mp (P.twist_fibonacci r)
  rw [P.twist_mixed,IsPrimitiveRoot.iff_orderOf,
    (Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime (by rw [c,f]; decide),f,c]

/-- With these labels, the twist of the mixed simple alone determines
the twists of both factors. -/
theorem mixed_twist_fifth (hm : r.IsModular ℂ) :
    twistScalar ℂ r (P.index 2) ^ 5 = twistScalar ℂ r (P.index 1) := by
  rw [P.twist_mixed,mul_pow,(P.twist_fibonacci r).pow_eq_one,one_mul,
    show (5 : ℕ) = 2*2+1 from rfl,pow_succ,pow_mul,P.twist_pointed r hm]
  rw [neg_one_sq,one_mul]

theorem ribbon_iff_mixed (hr : r.IsModular ℂ) (hs : s.IsModular ℂ) :
    r.EquivalentOver ℂ s ↔
      twistScalar ℂ r (P.index 2) = twistScalar ℂ s (Q.index 2) ∧
      ribbonSimpleDimension r (P.index 1) = ribbonSimpleDimension s (Q.index 1) := by
  constructor
  · intro h
    refine ⟨?_,((P.ribbon_iff_braided_sign Q r s).mp h).2⟩
    obtain ⟨E,w⟩ := h
    exact (E.twistScalar_map (r := r) (s := s) w (P.index 2)).symm.trans
      (congrArg (twistScalar ℂ s) (P.labels_fixed Q (FusionRulesEquiv.ofEquivalence ℂ E.equiv) 2))
  · rintro ⟨t,d⟩
    have p := (P.mixed_twist_fifth r hr).symm.trans
      ((congrArg (· ^ 5) t).trans (Q.mixed_twist_fifth s hs))
    have f : twistScalar ℂ r (P.index 3) = twistScalar ℂ s (Q.index 3) := by
      have ne : twistScalar ℂ s (Q.index 1) ≠ 0 := (Vafa.twistUnit ℂ s _).ne_zero
      apply mul_right_cancel₀ ne
      rw [← Q.twist_mixed,← p,← P.twist_mixed,t]
    have tw (i : Fin 4) : twistScalar ℂ r (P.index i) = twistScalar ℂ s (Q.index i) := by
      fin_cases i
      · exact (congrArg (twistScalar ℂ r) P.unit).trans ((twistScalar_vacuum_over ℂ r).trans
          ((twistScalar_vacuum_over ℂ s).symm.trans (congrArg (twistScalar ℂ s) Q.unit.symm)))
      · exact p
      · exact t
      · exact f
    let e := ModularDataEquiv.ofNumberedVectors P.index P.table Q.index Q.table r s
      P.unit Q.unit (P.dimensions Q r s d f) tw
    exact (e.lifts_of_rank_le_five hr (by rw [Nat.card_congr P.index.symm,Nat.card_fin];decide)).equivalent

end CatLib.Fibonacci.PointedFactors
