/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 19:19:45 +08:00
-/
module

public import CatLib.Models.WZW.Core
public import CatLib.Modular.PositiveTwist
public import CatLib.Classification.RankFour.Modular.Primality

@[expose] public section

/-! # Cyclic fusion rules for the level-one A-series models -/

noncomputable section
namespace CatLib.WZW.ALevelOne

open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

variable (n : ℕ) [NeZero n]

/-- Numbering by the residue of the highest weight. -/
def degreeLabels : ZMod (n+1) ≃ SimpleClass (Category n) := (degree n).symm.trans (labels n)

theorem degreeLabels_zero : degreeLabels n 0 = fusionUnitClass ℂ := by
  rw [degreeLabels, Equiv.trans_apply, ← degree_vacuum n, Equiv.symm_apply_apply]
  let := FusionCategory.simpleUnit (C := Category n) ℂ
  apply SimpleClass.of_eq_iff.mpr
  exact ⟨vacuumIso n⟩

theorem degreeLabels_fusion (a b c : ZMod (n+1)) :
    categoryRule ℂ (Category n) (degreeLabels n a) (degreeLabels n b) (degreeLabels n c) =
      if a + b = c then 1 else 0 := by
  refine (fusionMultiplicity_congr ℂ ((Model.typeA n).repIso ((degree n).symm a))
    ((Model.typeA n).repIso ((degree n).symm b))
    ((Model.typeA n).repIso ((degree n).symm c))).trans ?_
  refine (multiplicity n _ _ _).trans ?_
  simp only [Equiv.apply_symm_apply]

theorem cyclic_rule : FusionTable.Relabels (FusionTable.ofAdd (ZMod (n+1)))
    (categoryRule ℂ (Category n)) :=
  ⟨degreeLabels n,fun a b c => (degreeLabels_fusion n a b c).symm⟩

omit [NeZero n] in
theorem pointed : IsPointedTensorCategory (C := Category n) :=
  (inferInstance : PointedFusionCategory ℂ (Category n)).pointed

theorem prime_of_succ_prime (h : Nat.Prime (n+1)) :
    (RibbonCategory.ribbon (C := Category n)).IsPrimeModular ℂ :=
  RibbonStructure.isPrimeModular_of_prime_rank (modular n).modular ((rank n).symm ▸ h)

/-- In the cyclic category on four labels, the unique nontrivial
self-dual line has twist minus one. -/
theorem degree_two_twist :
    twistScalar ℂ (RibbonCategory.ribbon (C := Category 3)) (degreeLabels 3 2) = -1 := by
  refine (twistScalar_of_iso (RibbonCategory.ribbon (C := Category 3)) _
    ((Model.typeA 3).repIso ((degree 3).symm 2)) (twist_line 3 _)).trans ?_
  rw [Equiv.apply_symm_apply, show (2 : ZMod (3+1)).val = 2 by decide]
  rw [show (Real.pi : ℂ) * Complex.I * ↑(3 : ℕ) * ↑(2 : ℕ)^2 / ↑(3+1 : ℕ) =
    (3 : ℕ) * (Real.pi * Complex.I) by push_cast; ring, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  norm_num

theorem prime_three : (RibbonCategory.ribbon (C := Category 3)).IsPrimeModular ℂ := by
  let := SimpleClass.fintype ℂ (Category 3)
  refine RibbonStructure.isPrimeModular_of_rank_four (modular 3).modular (rank 3) ?_
  intro i hi hd _
  obtain ⟨a,rfl⟩ := (degreeLabels 3).surjective i
  have nz : a ≠ 0 := fun e => hi (e ▸ degreeLabels_zero 3)
  have sq := (premodularData (RibbonCategory.ribbon (C := Category 3))).hN1 (degreeLabels 3 a)
  rw [hd, ← degreeLabels_zero, degreeLabels_fusion] at sq
  have two : a = 2 :=
    (show ∀ x : ZMod 4, x ≠ 0 → (if x+x=0 then (1:ℕ) else 0) = 1 → x = 2 by decide) a nz sq
  rw [two, degreeLabels_fusion, degree_two_twist]
  exact ⟨by decide,by norm_num⟩

end CatLib.WZW.ALevelOne
