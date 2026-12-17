/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankThree.NearGroup.NearGroupPurity
public import CatLib.Classification.RankThree.SphericalCover.SignedDescent
public import CatLib.FusionRing.RankThree.WeakIntegrality

/-! # Spherical descent for a rank-three near-group rule

The dimension quotient of the spherical cover forces the signed coefficient
of the noninvertible simple to have its full multiplicity. Re-signing the
two generators then gives a monoidal section.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankThree
open CategoryTheory CategoryTheory.MonoidalCategory CatLib
open SelfDualSphericalization CatLib.RankTwo CatLib.FusionCenter
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- Every complex categorification of the near-group rule over the group of
order two admits a spherical structure, without any restriction on multiplicity. -/
theorem near_group_spherical (e : Fin 3 ≃ SimpleClass C) (hu : e 0 = fusionUnitClass ℂ) {m : ℕ}
    (ht : categoryTable ℂ e = selfDualTable 1 0 m 0) : AdmitsSphericalStructure C := by
  classical
  let sd := selfDualSimples_of_table e hu ht
  let c (i j l : Fin 3) := signedCoefficient sd (e i) (e j) (e l)
  let a := c 1 1 1
  let k := c 1 1 2
  let x := liftDimension sd e
  have bounds (i j l : Fin 3) : |c i j l| ≤ (selfDualTable 1 0 m 0 i j l : ℤ) ∧
      c i j l ≡ (selfDualTable 1 0 m 0 i j l : ℤ) [ZMOD 2] := by
    rw [← ht]
    exact signedCoefficient_bounds sd _ _ _
  have absA : |a| ≤ m := (bounds 1 1 1).1
  have modA : a % 2 = (m : ℤ) % 2 := (bounds 1 1 1).2
  have sk : k = 1 ∨ k = -1 := by
    have ab : |k| ≤ 1 := (bounds 1 1 2).1
    have mo : k % 2 = 1 % 2 := (bounds 1 1 2).2
    rw [abs_le] at ab
    omega
  have sl : c 2 2 1 = 0 := abs_nonpos_iff.mp (bounds 2 2 1).1
  have sn : c 2 2 2 = 0 := abs_nonpos_iff.mp (bounds 2 2 2).1
  have ch : SignedCharacter k (c 2 2 1) a (c 2 2 2) x := canonicalSignedCharacter sd e hu
  have y : x 2 = (k : ℂ) := by
    have h := ch.xy
    rw [sl, Int.cast_zero, zero_mul, add_zero, mul_comm (k : ℂ)] at h
    exact mul_left_cancel₀ (simple_quantumDimension_ne_zero ℂ (lift sd (e 1).rep).1) h
  have ysq : x 2 ^ 2 = 1 := by rcases sk with h | h <;> norm_num [y, h]
  have hx : x 1 ^ 2 = 2 + (a : ℂ) * x 1 := by
    have h := ch.xx
    rw [← y, ← pow_two, ysq] at h
    linear_combination h
  let P : Parameters := ⟨1, 0, m, 0, by simp⟩
  let u := P.dimension 1
  let v := P.dimension 2
  obtain ⟨hxx, _, hxy, _⟩ := P.dimension_equations
  change u*v = (1 : ℕ)*u+(0 : ℕ)*v at hxy
  simp only [Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, add_zero] at hxy
  have v1 : v = 1 := (mul_eq_left₀ (P.dimension_character.positive 1).ne').mp hxy
  change u^2 = 1 + (m : ℝ)*u + (1 : ℕ)*v at hxx
  rw [v1] at hxx
  have root : u^2 = 2 + (m : ℝ)*u := by norm_num at hxx; linarith
  have global : fusionGlobalFPDim (C := C) ℂ = 2 + u^2 := by
    rw [← categoryTable_globalFPDim ℂ e, ht]
    exact near_group_globalFPDim m u (P.dimension_character.positive 1) root
  let j (i : SimpleClass C) := selfDualLift (sd i).some
  have base : categoricalDimOfIso ℂ j = ∑ i : SimpleClass C, squaredNormOfIso ℂ (j i) := by
    unfold categoricalDimOfIso
    congr 1
    ext i
    simp
  have row (i : Fin 3) : squaredNormOfIso ℂ (j (e i)) = x i ^ 2 := by
    rw [squaredNorm_selfDualLift]
    change _ = (quantumDimension ℂ ((comparison sd).hom.app (e i).rep)) ^ 2
    rw [comparison_simple sd (e i).rep (sd (e i)).some]
  have dim : categoricalDimOfIso ℂ j = 2 + x 1^2 := by
    rw [base, ← Equiv.sum_comp e]
    simp only [row, Fin.sum_univ_three, ch.unit, one_pow, ysq]
    ring
  have absEq : |a| = (m : ℤ) := by
    by_cases hm : 2 ≤ m
    · have quotient := dimension_quotient sd j
      rw [dim, global, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_ofNat] at quotient
      have ab : a.natAbs ≤ m := by exact_mod_cast (show (a.natAbs : ℤ) ≤ m by simpa using absA)
      have eq := near_group_signed_purity hm ab hx (by exact_mod_cast root) quotient
      simpa only [Int.natCast_natAbs] using congrArg (fun n : ℕ => (n : ℤ)) eq
    · rw [abs_le] at absA
      rcases le_total 0 a with h | h
      · rw [abs_of_nonneg h]; omega
      · rw [abs_of_nonpos h]; omega
  let bx := decide (a < 0)
  let by_ := decide (k = -1)
  apply spherical_of_resigned_rankThree sd e hu ht bx by_
  · change signInt by_ * k = 1
    rcases sk with h | h <;> simp [by_, signInt, h]
  · change signInt bx * c 2 2 1 = 0
    simp [sl]
  · change signInt bx * a = m
    by_cases neg : a < 0
    · simpa [bx, signInt, neg, abs_of_neg neg] using absEq
    · simpa [bx, signInt, neg, abs_of_nonneg (le_of_not_gt neg)] using absEq
  · change signInt by_ * c 2 2 2 = 0
    simp [sn]

end CatLib.RankThree
