/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 02:42:45 +08:00
-/
module

public import CatLib.Models.WZW.ExceptionalThree.Dimensions

/-! # Casimir twists at G₂ level three -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.ExceptionalThree
open CategoryTheory MonoidalCategory Limits FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1300000

def q : ℂ := Complex.exp (Real.pi / 21 * Complex.I)

theorem q_prim : IsPrimitiveRoot q 42 := by
  unfold q
  convert Complex.isPrimitiveRoot_exp 42 (by decide) using 2
  push_cast
  ring

theorem q21 : q ^ 21 = -1 := by
  rw [q, ← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]
  push_cast
  ring_nf

theorem qmod (n : ℕ) : q ^ n = q ^ (n % 42) := by
  conv => lhs; rw [← Nat.mod_add_div n 42, pow_add, pow_mul, q_prim.pow_eq_one, one_pow, mul_one]

def exponent (i : Label) : ℕ :=
  let a := i.val 0
  let b := i.val 1
  6*a^2 + 6*a*b + 2*b^2 + 18*a + 10*b

theorem casimir (i : Label) : i.casimir = (exponent i : ℝ) / 3 := by
  have a := i.vector_system 0
  have b := i.vector_system 1
  rw [Weight.casimir_eq_sum]
  norm_num [DynkinType.rank, Fin.sum_univ_two, DynkinType.corootScale, DynkinType.d,
    DynkinType.lacing, DynkinType.cartan, CartanMatrix.G₂, Matrix.of_apply] at a b ⊢
  have h₀ : i.vector.val 0 = 2*(i.val 0 : ℝ) + i.val 1 := by linarith
  have h₁ : i.vector.val 1 = (i.val 0 : ℝ) + 2*i.val 1 / 3 := by linarith
  rw [h₀,h₁]
  unfold exponent
  push_cast
  ring

theorem twist_pow (i : Label) : i.twist = q ^ exponent i := by
  rw [Weight.twist, casimir, DynkinType.dualCoxeter_G₂, q, ← Complex.exp_nat_mul]
  push_cast
  ring_nf


def ω := q^14
def ζ := q^6

theorem primitive_three : IsPrimitiveRoot ω 3 := by
  exact q_prim.pow (by decide : 0 < 42) (by decide : 42 = 14*3)

theorem primitive_seven : IsPrimitiveRoot ζ 7 := by
  exact q_prim.pow (by decide : 0 < 42) (by decide : 42 = 6*7)

def phase : I → ℂ := ![1,ζ^2,ω^2,ζ,ζ^4,1]

theorem phases (i : I) : (weight i).twist = phase i := by
  rw [twist_pow,qmod]
  have e : ∀ i, exponent (weight i) % 42 = ![0,12,28,6,24,0] i := by decide +kernel
  rw [e]
  fin_cases i <;> norm_num [phase,Matrix.cons_val,ω,ζ,← pow_mul]

theorem twist (i : I) : R.θ.hom.app (line i) = phase i • 𝟙 (line i) := by
  let E : line i ≅ (quantumModel .G₂ 3).line (weight i) := (quantumModel .G₂ 3).repIso (weight i)
  have h : R.θ.hom.app ((quantumModel .G₂ 3).line (weight i)) = phase i • 𝟙 ((quantumModel .G₂ 3).line (weight i)) :=
    (phases i) ▸ (quantumModel .G₂ 3).twist (weight i)
  apply (cancel_mono E.hom).mp
  have n : E.hom ≫ R.θ.hom.app ((quantumModel .G₂ 3).line (weight i)) =
      R.θ.hom.app (line i) ≫ E.hom := R.θ.hom.naturality E.hom
  rw [← n,h,Linear.smul_comp,Linear.comp_smul,Category.comp_id]
  exact congrArg (phase i • ·) (Category.id_comp E.hom).symm

end CatLib.WZW.ExceptionalThree
