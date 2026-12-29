/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 08:08:15 +08:00
-/
module

public import CatLib.Models.WZW.ExceptionalTwo.Phases
public import CatLib.Models.WZW.SymplecticFour.Charge
public import CatLib.FusionCategory.Fibonacci.GoldenFactor
public import CatLib.Models.SlTwo.FibonacciEquivalence

/-! # The Fibonacci factor is the adjoint A₁ category at level three -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE7.Two
open CategoryTheory DynkinType MonoidalCategory ClosedSimpleClasses FusionCenter Finset Real
open scoped Classical goldenRatio
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] ClosedSimpleClasses.fusionCategory Abelian.hasFiniteBiproducts
local notation "U" => W E₇ 2
local notation "M" => quantumModel E₇ 2
local notation "R" => RibbonCategory.ribbon (C:=U)
local notation "Sub" => ClosedSimpleClasses ℂ U

local instance numbered : Fintype (SimpleClass U) := SimpleClass.fintype ℂ _

def index : Fin 6 ≃ SimpleClass U := labels.trans (M).labels

theorem fp (i : Fin 6) : fusionFPDim ℂ (index i).rep = dims i :=
  (quantumModel_fpDim (labels i)).trans (qdim i)

theorem phase (i : Fin 6) : twistScalar ℂ (R) (index i) =
    Complex.exp (π * Complex.I * expTable i / 40) :=
  ((M).twistScalar_eq _).trans (twist i)

theorem sub_fp (S : Sub) (j : SimpleClass S.Category) :
    fusionFPDim ℂ j.rep = fusionFPDim ℂ (S.simpleEquiv j).val.rep := by
  rw [S.fpDim_obj,fusionFPDim_iso ℂ (S.underlyingRepIso j)]

theorem locate (i : Fin 6) (d : dims i = φ) (p : twistScalar ℂ (R) (index i)^5 = 1) :
    i = 3 := by
  have a := Real.one_lt_goldenRatio
  have b : 1 < √2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have c : √2 < φ := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.goldenRatio_sq]
  have e : φ < √2*φ := by simpa using mul_lt_mul_of_pos_right b Real.goldenRatio_pos
  fin_cases i
  · exact (a.ne d).elim
  · exact (a.ne d).elim
  · exact (c.ne d).elim
  · rfl
  · change twistScalar ℂ (R) (index 4)^5 = 1 at p
    rw [phase,show expTable 4 = 72 by rfl,← Complex.exp_nat_mul] at p
    have h : Complex.exp (π * Complex.I) ^ 9 = 1 := by
      rw [← Complex.exp_nat_mul]
      push_cast at p ⊢
      convert p using 2
      ring
    rw [Complex.exp_pi_mul_I] at h
    norm_num at h
  · exact (e.ne' d).elim

open SlTwo SlTwo.SU2

/-- Its level-three identification preserves the twists as well. -/
theorem adjoint_ribbon (S : Sub) (e : Fin 2 ≃ SimpleClass S.Category)
    (o : e 0 = fusionUnitClass ℂ) (m : ∀ l, categoryTable ℂ e 1 1 l = 1) :
    TensorCategory.IsRibbonEquivalent ℂ (S.restrictRibbon (R)).θ (Transitive.evenRibbon 3).θ := by
  let N : Fibonacci.Numbering S.Category := ⟨e,o,m⟩
  have d : fusionFPDim ℂ (e 1).rep = φ := N.generatorFPDim
  have p : twistScalar ℂ (S.restrictRibbon (R)) (e 1) ^ 5 = 1 :=
    (N.primitive _).pow_eq_one
  refine (N.ribbon_iff evenThree (S.restrictRibbon (R)) (Transitive.evenRibbon 3)).mpr ?_
  change twistScalar ℂ (S.restrictRibbon (R)) (e 1) =
    twistScalar ℂ (Transitive.evenRibbon 3) (evenLabels 3 1)
  obtain ⟨i,h⟩ := index.surjective (S.simpleEquiv (e 1)).val
  rw [← Transitive.factor_twist,← h] at p ⊢
  rw [sub_fp,← h,fp] at d
  rw [locate i d p,phase,Transitive.even_twist,SlTwo.twist_def]
  rw [show expTable 3 = 112 by rfl,show (evenWeight 3 1).val = 2 by rfl]
  push_cast
  conv_rhs => rw [← mul_one (Complex.exp _),← Complex.exp_two_pi_mul_I,← Complex.exp_add]
  congr 1
  ring

theorem adjoint (S : Sub) (e : Fin 2 ≃ SimpleClass S.Category)
    (o : e 0 = fusionUnitClass ℂ) (m : ∀ l, categoryTable ℂ e 1 1 l = 1) :
    Nonempty (LinearBraidedEquivalence ℂ S.Category (EvenPart 3)) := by
  let N : Fibonacci.Numbering S.Category := ⟨e,o,m⟩
  exact (TensorCategory.isBraidedEquivalent_iff_nonempty ℂ _ _).mp
    ((N.ribbon_iff_braided _ _).mp (adjoint_ribbon S e o m))

end CatLib.WZW.TypeE7.Two
