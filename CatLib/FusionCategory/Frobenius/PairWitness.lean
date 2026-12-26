/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:25:13 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PairProjection

/-! # A numerical obstruction from the odd part of the center

Write the two FP dimensions as A√g, B√g and the values of the
complementary character as B√e, −A√e. A central row strictly between
the two bounds on its character must also pass the class equation.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical ComplexConjugate
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
open IntrinsicSphericalization
namespace Perron
local notation "γ" => fusionUniversalGrading ℂ C

/-- For a positive pivot the sum of squared simple dimensions computes
the global Frobenius–Perron dimension. -/
theorem sum_pivotal_sq_eq_globalFPDim (p : PivotalStructure C)
    (hp : ∀ i : I, ∃ a : ℝ, 0 < a ∧ pivotalDimension ℂ p i.rep = (a : ℂ)) :
    (∑ i : I, pivotalDimension ℂ p i.rep ^ 2) = (fusionGlobalFPDim (C := C) ℂ : ℂ) := by
  simp only [p.dimension_eq_fpDim_of_positive hp, fusionGlobalFPDim_eq_sum,
    Complex.ofReal_sum, Complex.ofReal_pow]

theorem pair_dimensions {x y : I} (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (ne : x ≠ y) (pair : piece C 1 x = {x,y})
    (p : PivotalStructure C)
    (hp : ∀ i : I, ∃ a : ℝ, 0 < a ∧ pivotalDimension ℂ p i.rep = (a : ℂ))
    (j : SimpleClass (Center C))
    (supp : ∀ i, i ≠ x → i ≠ y → restrictionCoeff ℂ (Center.forget C) i j = 0) :
    pivotalDimension ℂ p j.rep.1 = ((restrictionCoeff ℂ (Center.forget C) x j * f x +
      restrictionCoeff ℂ (Center.forget C) y j * f y : ℝ) : ℂ) ∧
    (∑ i : I, pivotalDimension ℂ p i.rep ^ 2) =
      ((2 * (f x ^ 2 + f y ^ 2) : ℝ) : ℂ) := by
  let r := restrictionCoeff ℂ (Center.forget C) x j
  let l := restrictionCoeff ℂ (Center.forget C) y j
  have denom : pivotalDimension ℂ p j.rep.1 = ((r * f x + l * f y : ℝ) : ℂ) := by
    rw [pivotalDimension_sum_simples]
    change ∑ i : I, (restrictionCoeff ℂ (Center.forget C) i j : ℂ) *
      pivotalDimension ℂ p i.rep = _
    rw [odd_row_sum ne j supp (fun i => pivotalDimension ℂ p i.rep)]
    simp only [p.dimension_eq_fpDim_of_positive hp,Complex.ofReal_add,Complex.ofReal_mul,
      Complex.ofReal_natCast,f,r,l]
  have num : (∑ i : I, pivotalDimension ℂ p i.rep ^ 2) =
      ((2 * (f x ^ 2 + f y ^ 2) : ℝ) : ℂ) := by
    rw [← pair_fp_mass two ne pair]
    exact sum_pivotal_sq_eq_globalFPDim p hp
  exact ⟨denom,num⟩

/-- A restriction row with positive character value and a divisibility
constraint on its dimension. -/
theorem pair_class_witness {x y : SimpleClass C} (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (odd : (γ).degree x ≠ 1) (ne : x ≠ y) (pair : piece C 1 x = {x,y}) (sd : x.rep ≅ x.repᘁ)
    (weak : IsWeaklyIntegralFusion (C := C) ℂ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ea : pairEigenvalue x y = a^2) (eb : f x / f y * a = b) :
    ∃ r l : ℕ, 0 < a*r - b*l ∧ a*r - b*l < a^2+b^2 ∧
      IsIntegral ℤ (((2 * (f x ^ 2 + f y ^ 2) / (r*f x + l*f y))^2 : ℝ) : ℂ) := by
  let := fusionCategory_center ℂ C
  let := SimpleClass.fintype ℂ (Center C)
  obtain ⟨p,hs,hp⟩ := positive_spherical_of_pseudoUnitary (pseudoUnitary_of_weaklyIntegral weak)
  obtain ⟨j,lo,hi⟩ := positive_deviation two odd ne pair sd p hs ha hb ea eb
  let r := restrictionCoeff ℂ (Center.forget C) x j
  let l := restrictionCoeff ℂ (Center.forget C) y j
  have nz : r ≠ 0 := by
    change 0 < a*r - b*l at lo
    intro z
    rw [z,Nat.cast_zero,mul_zero,zero_sub] at lo
    exact (not_lt_of_ge (mul_nonneg hb.le (Nat.cast_nonneg l))) (neg_pos.mp lo)
  have supp := (odd_row_support two odd pair p hs j (.inl nz)).1
  obtain ⟨denom,num⟩ := pair_dimensions two ne pair p hp j supp
  refine ⟨r,l,lo,hi,?_⟩
  rw [Complex.ofReal_pow,Complex.ofReal_div,← num,← denom]
  exact (sphericalClass_divisibility ℂ p hs j.rep).pow 2

def ClassWitness (A B g e : ℕ) : Prop :=
  ∃ r l : ℕ, A*l < B*r ∧ (B*r - A*l)^2 < e*(A^2+B^2)^2 ∧
    (A*r + B*l)^2 ∣ 4*g*(A^2+B^2)^2

theorem class_witness {x y : SimpleClass C} (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (odd : (γ).degree x ≠ 1) (ne : x ≠ y) (pair : piece C 1 x = {x,y}) (sd : x.rep ≅ x.repᘁ)
    (weak : IsWeaklyIntegralFusion (C := C) ℂ) {A B g e : ℕ}
    (pa : 0 < A) (pb : 0 < B) (pg : 0 < g) (pe : 0 < e)
    (hx : f x ^ 2 = (A^2*g : ℕ)) (hy : f y ^ 2 = (B^2*g : ℕ))
    (ev : pairEigenvalue x y = (B^2*e : ℕ)) :
    ClassWitness A B g e := by
  have ex : f x = A * Real.sqrt g := by
    rw [← Real.sqrt_sq (pos x).le,hx,Nat.cast_mul,Nat.cast_pow,
      Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]
  have ey : f y = B * Real.sqrt g := by
    rw [← Real.sqrt_sq (pos y).le,hy,Nat.cast_mul,Nat.cast_pow,
      Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]
  obtain ⟨r,l,lo,hi,int⟩ := pair_class_witness two odd ne pair sd weak
    (show 0 < B * Real.sqrt e by positivity) (show 0 < A * Real.sqrt e by positivity)
    (by rw [ev,mul_pow,Real.sq_sqrt (by positivity)]; push_cast; rfl)
    (by rw [ex,ey]; field_simp)
  have lift : 0 < (B : ℝ)*r - A*l ∧ (B : ℝ)*r - A*l < Real.sqrt e * (A^2+B^2 : ℝ) := by
    have hp : 0 < Real.sqrt e := by positivity
    constructor
    · apply pos_of_mul_pos_left _ hp.le
      linarith
    apply (mul_lt_mul_iff_left₀ hp).mp
    linarith
  have lt : A*l < B*r := by exact_mod_cast sub_pos.mp lift.1
  refine ⟨r,l,lt,?_,?_⟩
  · have bound := pow_lt_pow_left₀ lift.2 lift.1.le (by decide : 2 ≠ 0)
    rw [mul_pow (Real.sqrt _),Real.sq_sqrt (by positivity),
      ← Nat.cast_mul B r,← Nat.cast_mul A l,← Nat.cast_sub lt.le] at bound
    exact_mod_cast bound
  have pr : 0 < r := Nat.pos_of_mul_pos_left (Nat.zero_le _ |>.trans_lt lt)
  apply dvd_of_integral_natCast_div (K := ℂ) (by positivity)
  have eq : (2 * (f x ^ 2 + f y ^ 2) / (r*f x + l*f y))^2 =
      ((4*g*(A^2+B^2)^2 : ℕ) : ℝ) / ((A*r+B*l)^2 : ℕ) := by
    rw [hx,hy,ex,ey,show (r : ℝ)*(A * Real.sqrt g) + l*(B * Real.sqrt g) =
      (A*r+B*l : ℝ)*Real.sqrt g by ring,div_pow,mul_pow (A*r+B*l : ℝ),
      Real.sq_sqrt (by positivity)]
    push_cast
    field_simp
    ring
  rwa [eq,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast] at int

end Perron
end CatLib.Frobenius.Tower
