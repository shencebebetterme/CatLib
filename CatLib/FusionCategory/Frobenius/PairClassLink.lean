/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:29:37 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PairIndexSquare
public import CatLib.FusionCategory.Frobenius.PairSmall

/-! # Integral central row constraints from the complementary character -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter CharacterProjector Finset
open scoped Classical ComplexConjugate
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "J" => SimpleClass (Center C)
local notation "R" => restrictionCoeff ℂ (Center.forget C)
local notation "γ" => fusionUniversalGrading ℂ C

namespace Perron

theorem int_div_of_integral {a b : ℤ} (hb : b ≠ 0)
    (hi : IsIntegral ℤ ((a : ℂ) / b)) : b ∣ a := by
  have rat : IsIntegral ℤ ((a : ℚ) / b) :=
    (isIntegral_ratCast_iff (K := ℂ)).mp (by simpa only [Rat.cast_div,Rat.cast_intCast] using hi)
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp rat
  change (z : ℚ) = (a : ℚ) / b at hz
  have eq := (eq_div_iff (by exact_mod_cast hb : (b : ℚ) ≠ 0)).mp hz
  exact ⟨z,by rw [mul_comm]; exact_mod_cast eq.symm⟩

variable [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]

/-- The common radical cancels from the normalized Hopf link. -/
theorem link_row {x y : I} (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (odd : (γ).degree x ≠ 1) (ne : x ≠ y) (pair : piece C 1 x = {x,y}) (sd : x.rep ≅ x.repᘁ)
    (p : PivotalStructure C) (hs : p.IsSpherical)
    (hp : ∀ i : I, ∃ a : ℝ, 0 < a ∧ pivotalDimension ℂ p i.rep = (a : ℂ))
    {A B d : ℕ} (pa : 0 < A) (pb : 0 < B) (pd : 0 < d)
    {h : ℝ} (ph : 0 < h)
    (ex : f x = (A : ℝ) * d * h) (ey : f y = (B : ℝ) * d * h)
    (ev : pairEigenvalue x y = ((B : ℝ)*h)^2)
    (j : J) (hit : R x j ≠ 0 ∨ R y j ≠ 0) :
    ((A : ℤ)*R x j+B*R y j : ℤ) ∣ (d : ℤ)*(B*R x j-A*R y j : ℤ) := by
  obtain ⟨χ,hx,hy,code⟩ := pair_character two odd ne pair sd
  let r := R x j
  let l := R y j
  have nz : (A : ℤ)*r+B*l ≠ 0 := by
    rcases hit with hit|hit
    · have pr : 0 < r := Nat.pos_of_ne_zero hit
      positivity
    have pl : 0 < l := Nat.pos_of_ne_zero hit
    positivity
  have supp := (odd_row_support two odd pair p hs j hit).1
  obtain ⟨denom,num⟩ := pair_dimensions two ne pair p hp j supp
  have ratio : f x / f y * B = A := by rw [ex,ey]; field_simp
  rw [ev,Real.sqrt_sq (by positivity)] at hx hy
  rw [neg_mul,← mul_assoc,ratio] at hy
  have chi : χ (GrothendieckRing.of j.rep.1) = ((((B : ℝ)*r-A*l)*h : ℝ) : ℂ) := by
    rw [GrothendieckRing.of_eq_sum_simples ℂ,map_sum]
    refine Eq.trans (b := ∑ i : I, (R i j : ℂ) * χ (GrothendieckRing.of i.rep)) ?_ ?_
    · refine sum_congr rfl fun i _ => ?_
      simp [zsmul_eq_mul]
      exact .inl rfl
    rw [odd_row_sum ne j supp (fun i => χ (GrothendieckRing.of i.rep)),hx,hy]
    simp only [r,l,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_sub,Complex.ofReal_natCast]
    ring
  have size : 2 * (f x^2+f y^2) / (2*(1+(f x/f y)^2)*pairEigenvalue x y) = (d : ℝ)^2 := by
    rw [ex,ey,ev]
    field_simp
    ring
  have link := normalized_character p hs χ j
  rw [num,denom,code,chi,← Complex.ofReal_div,size,← Complex.ofReal_mul,
    ← Complex.ofReal_div,ex,ey] at link
  apply int_div_of_integral nz
  convert link using 1
  push_cast
  unfold r l at *
  field_simp [show (h : ℂ) ≠ 0 by exact_mod_cast ph.ne']

/-- Both the class equation and the normalized Hopf link constrain
each row, with no positivity assumption on its deviation. -/
theorem class_link_row {x y : I} (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (odd : (γ).degree x ≠ 1) (ne : x ≠ y) (pair : piece C 1 x = {x,y}) (sd : x.rep ≅ x.repᘁ)
    (p : PivotalStructure C) (hs : p.IsSpherical)
    (hp : ∀ i : I, ∃ a : ℝ, 0 < a ∧ pivotalDimension ℂ p i.rep = (a : ℂ))
    {A B d : ℕ} (pa : 0 < A) (pb : 0 < B) (pd : 0 < d)
    (ex : f x = (A : ℝ) * d) (ey : f y = (B : ℝ) * d)
    (ev : pairEigenvalue x y = (B : ℝ)^2)
    (j : J) (hit : R x j ≠ 0) :
    ((A : ℤ)*R x j+B*R y j : ℤ) ∣ 2*d*(A^2+B^2 : ℤ) ∧
    ((A : ℤ)*R x j+B*R y j : ℤ) ∣ (d : ℤ)*(B*R x j-A*R y j : ℤ) := by
  let r := R x j
  let l := R y j
  have nz : (A : ℤ)*r+B*l ≠ 0 := by have pr : 0 < r := Nat.pos_of_ne_zero hit; positivity
  have supp := (odd_row_support two odd pair p hs j (.inl hit)).1
  obtain ⟨denom,num⟩ := pair_dimensions two ne pair p hp j supp
  have cls := sphericalClass_divisibility ℂ p hs j.rep
  rw [num,denom,← Complex.ofReal_div,ex,ey] at cls
  have pr : 0 < r := Nat.pos_of_ne_zero hit
  change (A : ℤ)*r+B*l ∣ _ ∧ (A : ℤ)*r+B*l ∣ _
  constructor
  · apply int_div_of_integral nz
    convert cls using 1
    push_cast
    unfold r l at *
    field_simp
  exact link_row two odd ne pair sd p hs hp pa pb pd (h := 1) (by norm_num)
    (by simpa using ex) (by simpa using ey) (by simpa using ev) j (.inl hit)

end Perron
end CatLib.Frobenius.Tower
