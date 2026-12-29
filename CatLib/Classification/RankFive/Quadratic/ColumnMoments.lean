/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:07:09 +08:00
-/
module

public import CatLib.Classification.RankFive.Quadratic.Complement
public import CatLib.Classification.RankFive.Quadratic.SpectralColumn

/-! # The moment equations for columns of a complete character table -/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Quadratic
open CategoryTheory MonoidalCategory GrothendieckRing CharacterProjector InducedUnit
open IntrinsicSphericalization QuadraticCharacter Codegree Frobenius.Tower.OrbitDegree
open scoped Classical ComplexConjugate
attribute [local instance] Abelian.hasFiniteBiproducts dimensionField_finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "o" => fusionUnitClass (C := C) ℂ
local notation "K" => dimensionField C
local notation "R" => (GrothendieckRing C →+* ℂ)
local notation "G" => (ℂ ≃ₐ[ℚ] ℂ)
local notation "d" => (Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ))
local notation "D" => (fusionGlobalFPDim (C := C) ℂ)


theorem degree_pos {χ : R} {n : ℕ} (h : dualCodegree χ = n) : 0 < (n:ℝ) := by
  have p := dualCodegree_positive χ
  rwa [h,Complex.natCast_re] at p

namespace Frame
variable [Fintype (GrothendieckRing C →+* ℂ)]
variable {S : Frame C} {χ ψ ξ : GrothendieckRing C →+* ℂ}

theorem Triple.rational_mass (T : S.Triple χ ψ ξ) {f g h : ℕ}
    (hχ : dualCodegree χ = f) (hψ : dualCodegree ψ = g) (hξ : dualCodegree ξ = h) :
    S.P.mass = 1-1/(f:ℝ)-1/(g:ℝ)-1/(h:ℝ) := by
  have a := T.mass
  rw [hχ,hψ,hξ] at a
  have b : S.P.mass + (1/(f:ℝ)+1/(g:ℝ)+1/(h:ℝ)) = 1 := by
    apply Complex.ofReal_injective
    rw [ConjugatePair.mass] at a
    push_cast at a ⊢
    exact a
  linarith only [b]

/-- The first, second and third power sums are obtained by evaluating
the simple object, its product with its dual, and the product of its
square with its dual. Only the three entries in this column have to
be real. -/
theorem Triple.column (T : S.Triple χ ψ ξ) {f g h : ℕ}
    (hχ : dualCodegree χ = f) (hψ : dualCodegree ψ = g) (hξ : dualCodegree ξ = h)
    (i : I) (hi : i ≠ o) {x y z : ℝ}
    (eχ : χ (of i.rep) = x) (eψ : ψ (of i.rep) = y) (eξ : ξ (of i.rep) = z) :
    Nonempty (Column ⟨f,g,h,S.c⟩ x y z) := by
  let X := fusionFPDim ℂ i.rep
  let Y := S.value i
  let n := fusionMultiplicity ℂ i.rep i.rep i.rep
  have full := (row_card S.rank).trans S.rank.symm
  have a := full_unit_column (id : R → R) Function.injective_id full i
  have b := full_pair (id : R → R) Function.injective_id full i i
  have e := full_fusion (id : R → R) Function.injective_id full i i i
  rw [T.full_sum] at a b e
  simp only [id_eq,perron_entry,S.other_entry,eχ,eψ,eξ,fp_codegree,S.other_codegree,
    hχ,hψ,hξ,Complex.conj_ofReal,ite_true,ite_eq_right hi] at a b e
  have A : X/D + Y/S.P.lo + (x/f + y/g + z/h) = 0 := by exact_mod_cast a
  have B : X*X/D + Y*Y/S.P.lo + (x*x/f + y*y/g + z*z/h) = 1 := by exact_mod_cast b
  have E : X*X*X/D + Y*Y*Y/S.P.lo + (x*x*x/f + y*y*y/g + z*z*z/h) = n := by exact_mod_cast e
  refine ⟨X,Y,1/D,1/S.P.lo,n,S.coeff i,one_div_pos.mpr fusionGlobalFPDim_pos,
    one_div_pos.mpr S.P.lower_pos,fusionFPDim_rep_pos ℂ _,degree_pos hχ,degree_pos hψ,degree_pos hξ,
    S.value_ne i hi,?_,?_,?_,?_,?_⟩
  · change (fusionFPDim ℂ i.rep - S.value i)^2 = (S.c:ℝ)*(S.coeff i:ℝ)^2
    rw [S.coeff_eq,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),mul_comm]
  · simpa only [ConjugatePair.mass,S.top,add_comm (1/D)] using
      (T.rational_mass hχ hψ hξ).symm
  · dsimp only
    rw [one_div,one_div,inv_mul_eq_div,inv_mul_eq_div]
    linarith only [A]
  · dsimp only
    rw [one_div,one_div,inv_mul_eq_div,inv_mul_eq_div]
    simp only [pow_two]
    linarith only [B]
  · dsimp only
    rw [Int.cast_natCast,one_div,one_div,inv_mul_eq_div,inv_mul_eq_div]
    simp only [pow_succ,pow_zero,one_mul]
    linarith only [E]

end Frame

end CatLib.RankFive.Quadratic
