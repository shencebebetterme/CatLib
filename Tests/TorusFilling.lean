/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:39:16 +08:00
-/
import CatLib.ModularFunctor.TorusFilling

/-! # Normalization and slope invariance for torus fillings -/

open CatLib CatLib.FusionCenter CatLib.ModularFunctor CategoryTheory Matrix ModularGroup
open scoped MatrixGroups Classical

-- Changing longitude and reversing the slope both preserve the unoriented slope.
example (A : SL(2, ℤ)) (n : ℤ) : SameSlope A (-(A * T ^ n)) := by
  right
  intro i
  simp [SpecialLinearGroup.coe_mul, coe_T_zpow, Matrix.mul_apply, Fin.sum_univ_two]

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    [Fintype (SimpleClass C)] (r : RibbonStructure C) (hm : r.IsModular ℂ)
    {K : Type*} [Fintype K]
local notation "L" => SimpleClass C

-- Filling at the primitive slope (2,3) has a well-defined squared norm.
example (f : K → EuclideanSpace ℂ (Fin 1 → L)) :
    ∃! t : ℝ, 0 ≤ t ∧ t ≤ ∑ k, ‖f k‖ ^ 2 ∧
      ∀ ρ : SL(2, ℤ) →* GL L ℂ,
        ProjGenLinGroup.mk.comp ρ = ribbonProjectiveRepresentationOver ℂ r hm →
        ∀ A : Fin 1 → SL(2, ℤ), (∀ j, (A j 0 0 = 2 ∧ A j 1 0 = 3) ∨
          (A j 0 0 = -2 ∧ A j 1 0 = -3)) → ‖fillTori ρ A f‖ ^ 2 = t :=
  existsUnique_fillTori_norm_sq r hm (fun _ => 2) (fun _ => 3)
    (fun _ => ⟨-1, 1, by norm_num⟩) f

-- A product of transported vacua attains the upper bound.
example (ρ : SL(2, ℤ) →* GL L ℂ)
    (hρ : ProjGenLinGroup.mk.comp ρ = ribbonProjectiveRepresentationOver ℂ r hm)
    (A : Fin 2 → SL(2, ℤ)) (a : K → ℂ) :
    let v := transportedVacuum (fusionUnitClass (C := C) ℂ) (fun j => (ρ (A j)).val)
    ‖fillTori ρ A (fun k => a k • v)‖ ^ 2 = ∑ k, ‖a k • v‖ ^ 2 := by
  intro v
  have hn : ‖v‖ = 1 :=
    norm_transportedVacuum _ fun j => ribbon_linearLift_unitary r hm ρ hρ (A j)
  exact (partialPairing_norm_sq_eq_iff hn _).mpr fun k => ⟨a k, rfl⟩

#print axioms ribbon_linearLift_unitary
#print axioms vacuumColumn_sameSlope
#print axioms fillTori_one
#print axioms fillTori_norm_sq_le
#print axioms fillTori_sameSlope
#print axioms existsUnique_fillTori_norm_sq
