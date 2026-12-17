/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Sphericalization.Descent
public import CatLib.Classification.RankThree.SphericalCover.SignedCharacter

/-! # Descent of a rank-three signed table -/

@[expose] public section
noncomputable section
namespace CatLib.RankThree

open CategoryTheory CategoryTheory.MonoidalCategory CatLib
open SelfDualSphericalization CatLib.RankTwo
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  (sd : SelfDualSimples C) (e : Fin 3 ≃ SimpleClass C) (hu : e 0 = fusionUnitClass ℂ)

include hu in
/-- The four equations for re-signing the two nonunit generators suffice for
the spherical descent of the rank-three table. -/
theorem spherical_of_resigned_rankThree {k l m n : ℕ}
    (ht : categoryTable ℂ e = selfDualTable k l m n) (bx by_ : Bool)
    (hk : signInt by_ * signedCoefficient sd (e 1) (e 1) (e 2) = k)
    (hl : signInt bx * signedCoefficient sd (e 2) (e 2) (e 1) = l)
    (hm : signInt bx * signedCoefficient sd (e 1) (e 1) (e 1) = m)
    (hn : signInt by_ * signedCoefficient sd (e 2) (e 2) (e 2) = n) : AdmitsSphericalStructure C := by
  classical
  let c (i j l : Fin 3) := signedCoefficient sd (e i) (e j) (e l)
  let b : Fin 3 → Bool := ![false,bx,by_]
  apply spherical_of_resigned sd (b ∘ e.symm)
  intro i j t
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  obtain ⟨t,rfl⟩ := e.surjective t
  simp only [Function.comp_apply,Equiv.symm_apply_apply]
  change (signInt (b i) * signInt (b j) * signInt (b t)) * c i j t = (categoryTable ℂ e i j t : ℤ)
  rw [ht]
  have u (i j : Fin 3) : c i j 0 = if i = j then 1 else 0 := by
    simp [c,hu,signedCoefficient_unit]
  have u1 (i j : Fin 3) : c 0 i j = c j i 0 := signedCoefficient_swap_outer sd _ _ _
  have u2 (i j : Fin 3) : c i 0 j = c i j 0 := signedCoefficient_swap_last sd _ _ _
  have a : c 1 2 1 = c 1 1 2 := signedCoefficient_swap_last sd _ _ _
  have d : c 1 2 2 = c 2 2 1 := signedCoefficient_swap_outer sd _ _ _
  have g : c 2 1 1 = c 1 1 2 := signedCoefficient_swap_outer sd _ _ _
  have v : c 2 1 2 = c 2 2 1 := signedCoefficient_swap_last sd _ _ _
  change signInt by_ * c 1 1 2 = k at hk
  change signInt bx * c 2 2 1 = l at hl
  change signInt bx * c 1 1 1 = m at hm
  change signInt by_ * c 2 2 2 = n at hn
  fin_cases i <;> fin_cases j <;> fin_cases t <;>
    simp [b,selfDualTable,u,u1,u2,a,d,g,v] <;>
    cases bx <;> cases by_ <;> norm_num [signInt] at * <;> omega

/-- The integer associativity relation of the signed presentation follows
already from its character equations and the nonzero second dimension. -/
theorem SignedCharacter.associativity {k l m n : ℤ} {a : Fin 3 → ℂ}
    (ha : SignedCharacter k l m n a) (nz : a 2 ≠ 0) : k^2 + l^2 = k*n + l*m + 1 := by
  have eq : ((k : ℂ)^2 + (l : ℂ)^2 - (k*n + l*m + 1)) * a 2 = 0 := by
    linear_combination (a 2 - k)*ha.xx + ((m : ℂ)-l-a 1)*ha.xy + (k : ℂ)*ha.yy
  exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right nz)

include sd hu in
/-- Every categorification of the surviving cubic table K(1,1,1,0)
has a spherical structure. The one-dimensional mixed channels fix the two
sign choices, and signed associativity fixes the sign of the third channel. -/
theorem cubic_candidate_spherical (ht : categoryTable ℂ e = selfDualTable 1 1 1 0) :
    AdmitsSphericalStructure C := by
  let c := fun i j l => signedCoefficient sd (e i) (e j) (e l)
  have bounds (i j l : Fin 3) : |c i j l| ≤ (selfDualTable 1 1 1 0 i j l : ℤ) ∧
      c i j l ≡ (selfDualTable 1 1 1 0 i j l : ℤ) [ZMOD 2] := by
    rw [← ht]
    exact signedCoefficient_bounds sd _ _ _
  have sign {x : ℤ} (h : |x| ≤ 1 ∧ x ≡ 1 [ZMOD 2]) : x = 1 ∨ x = -1 := by
    rcases h with ⟨h,m⟩
    rw [abs_le] at h
    change x % 2 = 1 % 2 at m
    omega
  have sk := sign (show |c 1 1 2| ≤ 1 ∧ c 1 1 2 ≡ 1 [ZMOD 2] from bounds 1 1 2)
  have sl := sign (show |c 2 2 1| ≤ 1 ∧ c 2 2 1 ≡ 1 [ZMOD 2] from bounds 2 2 1)
  have sn : c 2 2 2 = 0 := abs_nonpos_iff.mp (bounds 2 2 2).1
  have assoc := (canonicalSignedCharacter sd e hu).associativity
    (show liftDimension sd e 2 ≠ 0 from FusionCenter.simple_quantumDimension_ne_zero ℂ (lift sd (e 2).rep).1)
  change (c 1 1 2)^2 + (c 2 2 1)^2 = c 1 1 2 * c 2 2 2 + c 2 2 1 * c 1 1 1 + 1 at assoc
  let bx := decide (c 2 2 1 = -1)
  let by_ := decide (c 1 1 2 = -1)
  apply spherical_of_resigned_rankThree sd e hu ht bx by_
  all_goals
    change signInt _ * c _ _ _ = _
    rcases sk with hk | hk <;> rcases sl with hl | hl <;>
      norm_num [bx,by_,signInt,hk,hl,sn] at assoc ⊢ <;> omega

include hu in
/-- The table itself supplies the self-duality used in the cubic descent. -/
theorem cubic_categorification_spherical (ht : categoryTable ℂ e = selfDualTable 1 1 1 0) :
    AdmitsSphericalStructure C :=
  cubic_candidate_spherical (selfDualSimples_of_table e hu ht) e hu ht

end CatLib.RankThree
