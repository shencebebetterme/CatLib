/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 20:21:14 +08:00
-/
module

public import CatLib.FusionCategory.SmallGlobal.FourRows
public import CatLib.Classification.RankTwo.ClosedSquare
public import CatLib.FusionRing.Table.CodegreeMatrix

/-! # Fusion obstructions for the two four-object Perron rows -/

@[expose] public section
noncomputable section
namespace CatLib.SmallGlobal
open CategoryTheory MonoidalCategory FusionCenter InducedUnit CharacterProjector Codegree
open scoped Classical ComplexConjugate IntermediateField
open IntermediateField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
variable (P : PivotalStructure C) (hs : P.IsSpherical)
local notation "R" => Real.sqrt 2

private theorem coeff {m n : ℤ} (eq : (m:ℝ) + (n:ℝ)*R = 0) : m = 0 ∧ n = 0 := by
  by_cases z : n = 0
  · simpa [z] using eq
  apply False.elim
  apply irrational_sqrt_two
  refine ⟨-(m:ℚ)/n,?_⟩
  push_cast
  apply (div_eq_iff (show (n:ℝ) ≠ 0 by exact_mod_cast z)).mpr
  linarith

private theorem split_product {a b c e : ℕ}
    (h : (1+R)*(1+R) = a + b*(1+R) + c*(1+R) + e) :
    a+e = 1 ∧ b+c = 2 := by
  have r := coeff (m := (a:ℤ)+b+c+e-3) (n := (b:ℤ)+c-2) (by
    push_cast
    linear_combination -h + Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))
  omega

private theorem large_product {a b c e : ℕ}
    (h : (1+R)*(1+R) = a + b*(1+R) + c*(1+R) + e*(3+2*R)) :
    a+e = 1 ∧ b+c+2*e = 2 := by
  have r := coeff (m := (a:ℤ)+b+c+3*e-3) (n := (b:ℤ)+c+2*e-2) (by
    push_cast
    linear_combination -h + Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))
  omega

variable (e : Fin 4 ≃ SimpleClass C) (unit : e 0 = fusionUnitClass ℂ)
    (one : fusionFPDim ℂ (e 1).rep = 1+Real.sqrt 2)
    (two : fusionFPDim ℂ (e 2).rep = 1+Real.sqrt 2)

local notation "t" => categoryTable ℂ e
local notation "j" => (fun i => e.symm (fusionDualClass ℂ (e i)))
local notation "p" => (fun i => fusionFPDim ℂ (SimpleClass.rep (e i)))
include unit one two

theorem product (i k : Fin 4) :
    p i * p k = t i k 0 + t i k 1 * (1+R) + t i k 2 * (1+R) + t i k 3 * p 3 := by
  have a := fusionFPDim_simple_character.2 (e i) (e k)
  rw [← e.sum_comp,Fin.sum_univ_four] at a
  simpa [unit,one,two,fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ),categoryTable] using a

local notation "J" => e.symm (fusionDualClass ℂ (e 1))

theorem exclude_large (big : fusionFPDim ℂ (e 3).rep = 3+2*R) : False := by
  have laws : (t).Laws 0 j := by simpa [← unit] using categoryTable_laws ℂ e
  have jd : p J = 1+R := (categoryTable_fpDim ℂ e _).symm.trans
    ((laws.fpDim_dual 1).trans ((categoryTable_fpDim ℂ e _).trans one))
  have v := product e unit one two 1 J
  have w := product e unit one two J 2
  dsimp only at v w jd
  rw [one,jd,big] at v
  rw [jd,two,big] at w
  obtain ⟨v₁,v₂⟩ := large_product v
  obtain ⟨w₁,w₂⟩ := large_product w
  have a : t 1 J 0 = 1 := by rw [laws.coeff_unit,ite_eq_left rfl]
  have b : t J 2 0 = 0 := by rw [laws.coeff_unit,laws.dual_involutive,ite_eq_right (by decide)]
  have c : t 1 J 2 = 0 := by
    rw [laws.reciprocity 1]
    have hn : J ≠ 0 := by
      intro h
      rw [h,unit,fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ),fusionFPDim_unit] at jd
      linarith [root_bounds.1]
    have ht : J ≠ 3 := by
      intro h
      rw [h,big] at jd
      linarith [root_bounds.1]
    have either : J = 1 ∨ J = 2 := by omega
    rcases either with h|h <;> rw [h] at b w₁ w₂ ⊢ <;> omega
  have l : t 1 J 1 = 2 := by omega
  have jj : J = 1 := by
    have h := laws.dual_mul 1 J 1
    rw [laws.dual_involutive] at h
    generalize J = z at h c l a v₁ ⊢
    have enum : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by omega
    rcases enum with rfl|rfl|rfl|rfl <;> first | rfl | omega
  rw [jj] at a v₁ c l
  have m := RankTwo.closed_square_multiplicity_le_one e unit (by decide : (1:Fin 4) ≠ 0) a
    (by
      intro k h0 h1
      rcases (show k = 2 ∨ k = 3 by omega) with rfl|rfl
      · exact c
      · omega)
  omega

omit unit one two in
private theorem impossible {x y z : ℂ} {a b : ℕ}
    (sqz : z^2 = 1) (act : x*z = y) (sum : 1+x^2+y^2+z^2 = 8)
    (rule : x*x = 1+(a:ℂ)*x+b*y) : False := by
  subst y
  rw [mul_pow,sqz,mul_one] at sum
  have sx : x^2 = 3 := by linear_combination sum/2
  have lin : ∃ n : ℤ, (n:ℂ)*x = 2 := by
    rcases sq_eq_one_iff.mp sqz with h|h
    · refine ⟨a+b,?_⟩
      rw [h] at rule
      push_cast
      linear_combination sx - rule
    · refine ⟨a-b,?_⟩
      rw [h] at rule
      push_cast
      linear_combination sx - rule
  obtain ⟨n,hn⟩ := lin
  have h := congrArg (·^2) hn
  rw [mul_pow,sx] at h
  have : n^2*3 = (2:ℤ)^2 := by exact_mod_cast h
  omega

local notation "q" => (fun i => pivotalDimension ℂ P (SimpleClass.rep (e i)))
include hs in
theorem exclude_small (small : fusionFPDim ℂ (e 3).rep = 1)
    (dim : (∑ i : L, pivotalDimension ℂ P i.rep ^ 2) = (8:ℂ)) : False := by
  have laws : (t).Laws 0 j := by simpa [← unit] using categoryTable_laws ℂ e
  have jd (i : Fin 4) : p (j i) = p i := (categoryTable_fpDim ℂ e _).symm.trans
    ((laws.fpDim_dual i).trans (categoryTable_fpDim ℂ e _))
  have qd (i : Fin 4) : q (j i) = q i := by
    simp only [Equiv.apply_symm_apply]
    exact (pivotalDimension_dual_conj P (e i)).trans (sphericalDimension_real P hs _)
  have qu : q 0 = 1 := by
    dsimp only
    rw [unit]
    exact (congrArg _ (pivotalDimension_iso P (fusionUnitClassRepIso ℂ))).trans
      (pivotalDimension_unit P)
  have mult (i k : Fin 4) :
      q i*q k = t i k 0 + t i k 1*q 1 + t i k 2*q 2 + t i k 3*q 3 := by
    have h := (pivotalDimension_tensor ℂ P (e i).rep (e k).rep).symm.trans
      (pivotalDimension_sum_simples ℂ P _)
    rw [← e.sum_comp,Fin.sum_univ_four] at h
    dsimp only at qu
    simpa [categoryTable,fusionMultiplicity,qu] using h
  have v := product e unit one two 1 J
  have w := product e unit one two J 2
  have jd1 := jd 1
  dsimp only at v w jd1
  rw [one] at jd1
  rw [one,jd1,small,mul_one] at v
  rw [jd1,two,small,mul_one] at w
  have a : t 1 J 0 = 1 := by rw [laws.coeff_unit,ite_eq_left rfl]
  have b : t J 2 0 = 0 := by rw [laws.coeff_unit,laws.dual_involutive,ite_eq_right (by decide)]
  have c : t 1 J 3 = 0 := by have := (split_product v).1; omega
  have l : t 1 3 2 = 1 := by rw [laws.reciprocity 1]; have := (split_product w).1; omega
  have zero (a b c : ℕ) (h : (a:ℝ) + b*(1+R) + c = 0) :
      a = 0 ∧ b = 0 ∧ c = 0 := by
    have hb : 0 ≤ (b:ℝ)*R := by positivity
    have he : (a:ℝ) + b + c ≤ 0 := by linarith
    have : a + b + c ≤ 0 := by exact_mod_cast he
    omega
  have act : q 1 * q 3 = q 2 := by
    have h := product e unit one two 1 3
    dsimp only at h
    rw [one,small,l] at h
    obtain ⟨u,r,s⟩ := zero (t 1 3 0) (t 1 3 1) (t 1 3 3) (by push_cast at h; linarith)
    rw [mult,u,r,s,l]
    simp
  have z : q 3 ^ 2 = 1 := by
    have h := product e unit one two 3 (j 3)
    have jd3 := jd 3
    dsimp only at h jd3
    have hu : t 3 (j 3) 0 = 1 := laws.coeff_unit _ _ |>.trans (ite_eq_left rfl)
    dsimp only at hu
    rw [jd3,small,hu] at h
    obtain ⟨_,r,s⟩ := zero 0 (t 3 (j 3) 1 + t 3 (j 3) 2) (t 3 (j 3) 3)
      (by push_cast at h ⊢; linarith)
    obtain ⟨r₁,r₂⟩ := Nat.add_eq_zero_iff.mp r
    rw [sq]
    have k := mult 3 (j 3)
    rw [qd 3,r₁,r₂,s] at k
    dsimp only at k
    simpa [hu] using k
  have val := mult 1 J
  have q1 := qd 1
  dsimp only at val q1
  rw [q1,a,c] at val
  rw [← e.sum_comp,Fin.sum_univ_four] at dim
  dsimp only at qu
  rw [qu,one_pow] at dim
  exact impossible (a := t 1 J 1) (b := t 1 J 2) z act dim (by simpa using val)

omit unit one two in
include hs in
/-- Yu, Corollary 4.7, first assertion, for arbitrary spherical categories. -/
theorem eight (dim : (∑ i : L, pivotalDimension ℂ P i.rep ^ 2) = (8:ℂ)) :
    IsWeaklyIntegralFusion (C := C) ℂ := by
  by_contra nw
  obtain ⟨l,u,x,y,h⟩ := four_rows P hs dim nw
  exact h.elim (fun sm => exclude_small P hs l u x y sm dim) (exclude_large l u x y)

end CatLib.SmallGlobal
