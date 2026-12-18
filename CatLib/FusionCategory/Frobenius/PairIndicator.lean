/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:42:12 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PairCutoff
public import CatLib.FusionCategory.Frobenius.PairResidue

/-! # A congruence from the second indicators of the two odd simples -/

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
local notation "F" => fusionBasedRingData (C := C) ℂ
local notation "T" => BasedRingData.upperCentralSeries (F)

variable [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
local notation "J" => SimpleClass (Center C)
local notation "R" => restrictionCoeff ℂ (Center.forget C)

theorem indicator_residue {x y : I} (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (ne : x ≠ y) (pair : piece C 1 x = {x,y})
    (odd : (γ).degree x ≠ 1) (sd : x.rep ≅ x.repᘁ)
    (p : PivotalStructure C) (hs : p.IsSpherical)
    (hp : ∀ i : I, ∃ a : ℝ, 0 < a ∧ pivotalDimension ℂ p i.rep = (a : ℂ))
    (sy : y.rep ≅ y.repᘁ) {A B g P : ℕ} (ba : B < A) (pp : 0 < P)
    (ex : f x = A * Real.sqrt g) (ey : f y = B * Real.sqrt g)
    (dvd : ∀ j : J, (P : ℤ)^2 ∣ ((B : ℤ)*R x j-A*R y j)*(A*R x j+B*R y j : ℤ)) :
    P^2 ∣ 2*g*(A^2+B^2)*(A^2-B^2) := by
  have oy := (odd_support two odd pair y).mpr (.inr rfl)
  have nx : x ≠ fusionUnitClass ℂ := fun h => odd (by rw [h,(γ).degree_unit])
  have ny : y ≠ fusionUnitClass ℂ := fun h => oy (by rw [h,(γ).degree_unit])
  have mx := induction_moments p hs x nx
  have my := induction_moments p hs y ny
  let z := twistScalar ℂ (ribbonCenterOfSpherical ℂ p hs)
  let u := secondIndicator p x.rep
  let v := secondIndicator p y.rep
  let D := ∑ i : I, pivotalDimension ℂ p i.rep ^ 2
  let h : ℂ := Real.sqrt g
  have h2 : h^2 = (g : ℂ) := by rw [show h = ((Real.sqrt g : ℝ) : ℂ) from rfl,
    ← Complex.ofReal_pow,Real.sq_sqrt (by positivity),Complex.ofReal_natCast]
  have hi : IsIntegral ℤ h := IsIntegral.of_pow (by decide : 0 < 2)
    (by rw [h2]; exact isIntegral_natCast _)
  have size : D = 2*g*(A^2+B^2 : ℂ) := by
    have val : D = ((fusionGlobalFPDim (C := C) ℂ : ℝ) : ℂ) := by
      unfold D
      simp only [p.dimension_eq_fpDim_of_positive hp,fusionGlobalFPDim,Complex.ofReal_sum,Complex.ofReal_pow]
      exact sum_congr (by ext; simp) (fun i _ => rfl)
    rw [val,pair_fp_mass two ne pair,ex,ey,mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    push_cast
    ring
  have core : IsIntegral ℤ (((B*u-A*v)*D) / (P : ℂ)^2) := by
    rw [show (B*u-A*v)*D = (B : ℂ)*(D*u)-A*(D*v) by ring,← mx.second,← my.second,
      mul_sum,mul_sum,← sum_sub_distrib,sum_div]
    apply IsIntegral.sum
    intro j _
    by_cases hit : R x j ≠ 0 ∨ R y j ≠ 0
    · have dim := (pair_dimensions two ne pair p hp j (odd_row_support two odd pair p hs j hit).1).1
      rw [ex,ey] at dim
      obtain ⟨k,eq⟩ := dvd j
      have ck : ((B : ℂ)*R x j-A*R y j)*(A*R x j+B*R y j : ℂ) = P^2*(k : ℂ) :=
        by exact_mod_cast eq
      convert ((isIntegral_intCast k).mul hi).mul ((mx.integral j).pow 2) using 1
      rw [div_eq_iff (pow_ne_zero 2 (by exact_mod_cast pp.ne' : (P : ℂ) ≠ 0)),dim]
      push_cast
      unfold h
      linear_combination ((Real.sqrt g : ℝ) : ℂ) * (z j)^2 * ck
    push Not at hit
    simp [hit.1,hit.2,isIntegral_zero]
  have signs (a : ℂ) (ha : a = 1 ∨ a = -1) : IsIntegral ℤ a ∧ a^2 = 1 := by
    rcases ha with rfl|rfl <;> norm_num [isIntegral_one]
  obtain ⟨iu,su⟩ := signs u (secondIndicator_selfDual p x.rep sd)
  obtain ⟨iv,sv⟩ := signs v (secondIndicator_selfDual p y.rep sy)
  apply dvd_of_integral_natCast_div (K := ℂ) (by positivity)
  convert core.mul (((isIntegral_natCast A).mul iv).add ((isIntegral_natCast B).mul iu)).neg using 1
  rw [size,Nat.cast_mul,Nat.cast_sub (Nat.pow_le_pow_left ba.le 2)]
  push_cast
  have nz : (P : ℂ) ≠ 0 := by exact_mod_cast pp.ne'
  field_simp
  linear_combination (g : ℂ)*(A^2+B^2 : ℂ)*((B : ℂ)^2*su - (A : ℂ)^2*sv)

theorem class_row {x y : I} (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (ne : x ≠ y) (pair : piece C 1 x = {x,y})
    (odd : (γ).degree x ≠ 1)
    (p : PivotalStructure C) (hs : p.IsSpherical)
    (hp : ∀ i : I, ∃ a : ℝ, 0 < a ∧ pivotalDimension ℂ p i.rep = (a : ℂ))
    {A B g : ℕ} (pa : 0 < A) (pg : 0 < g)
    (ex : f x = A * Real.sqrt g) (ey : f y = B * Real.sqrt g)
    (j : J) (hit : R x j ≠ 0) :
    (A*R x j+B*R y j)^2 ∣ 4*g*(A^2+B^2)^2 := by
  obtain ⟨denom,num⟩ := pair_dimensions two ne pair p hp j (odd_row_support two odd pair p hs j (.inl hit)).1
  let r := R x j
  let l := R y j
  have pr : 0 < r := Nat.pos_of_ne_zero hit
  have int := (sphericalClass_divisibility ℂ p hs j.rep).pow 2
  rw [num,denom,← Complex.ofReal_div,← Complex.ofReal_pow] at int
  apply dvd_of_integral_natCast_div (K := ℂ) (by change ((A*r+B*l)^2 : ℕ) ≠ 0; positivity)
  have eq : (2 * (f x ^ 2 + f y ^ 2) / (r*f x + l*f y))^2 =
      ((4*g*(A^2+B^2)^2 : ℕ) : ℝ) / ((A*r+B*l)^2 : ℕ) := by
    rw [ex,ey,show (r : ℝ)*(A * Real.sqrt g) + l*(B * Real.sqrt g) =
      (A*r+B*l : ℝ)*Real.sqrt g by ring,div_pow,mul_pow (A*r+B*l : ℝ),
      mul_pow (↑A : ℝ) (Real.sqrt g),mul_pow (↑B : ℝ) (Real.sqrt g),Real.sq_sqrt (by positivity)]
    push_cast
    field_simp
    ring
  rwa [eq,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast] at int

omit [IsFusionCategory ℂ (Center C)] [Fintype J] in
/-- A necessary congruence for every proposed index. Only the class
equation for rows meeting the first label needs to be tested. -/
theorem pair_indicator_test {x y : I} (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (ne : x ≠ y) (pair : piece C 1 x = {x,y})
    (odd : (γ).degree x ≠ 1) (weak : IsWeaklyIntegralFusion (C := C) ℂ)
    {A B g e P : ℕ} (pb : 0 < B) (ba : B < A) (pg : 0 < g) (pe : 0 < e)
    (pp : 0 < P) (cop : A.Coprime P) (dv : P ∣ A^2+B^2)
    (small : 2*e*(A^2+B^2)^2 < A^2*P^2)
    (rows : ∀ r l : ℕ, r ≠ 0 → (A*r+B*l)^2 ∣ 4*g*(A^2+B^2)^2 → P ∣ A*r+B*l)
    (hx : f x ^ 2 = (A^2*g : ℕ)) (hy : f y ^ 2 = (B^2*g : ℕ))
    (ev : pairEigenvalue x y = (B^2*e : ℕ)) :
    P^2 ∣ 2*g*(A^2+B^2)*(A^2-B^2) := by
  let := fusionCategory_center ℂ C
  let := SimpleClass.fintype ℂ (Center C)
  obtain ⟨p,hs,hp⟩ := positive_spherical_of_pseudoUnitary (pseudoUnitary_of_weaklyIntegral weak)
  have ex : f x = A * Real.sqrt g := by
    rw [← Real.sqrt_sq (pos x).le,hx,Nat.cast_mul,Nat.cast_pow,
      Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]
  have ey : f y = B * Real.sqrt g := by
    rw [← Real.sqrt_sq (pos y).le,hy,Nat.cast_mul,Nat.cast_pow,
      Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]
  have diff : f x ≠ f y := by
    rw [ex,ey]
    exact (mul_lt_mul_of_pos_right (by exact_mod_cast ba : (B : ℝ) < A) (by positivity)).ne'
  obtain ⟨sd⟩ := odd_pair_selfDual two pair odd diff
  have rev : piece C 1 y = {y,x} := by
    rw [(piece_eq_iff _ _ _).mpr (show y ∈ piece C 1 x by rw [pair]; simp),pair,Set.pair_comm]
  obtain ⟨sy⟩ := odd_pair_selfDual two rev ((odd_support two odd pair y).mpr (.inr rfl)) (Ne.symm diff)
  apply indicator_residue two ne pair odd sd p hs hp sy ba pp ex ey
  apply propagate_residue (R x) (R y) cop dv small (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd dv 2) _)
  · have norm := deviation_norm two odd ne pair sd p hs
      (show 0 < B * Real.sqrt e by positivity) (b := A * Real.sqrt e)
      (by rw [ev,mul_pow,Real.sq_sqrt (by positivity)]; push_cast; rfl)
      (by rw [ex,ey]; field_simp)
    have real : ∑ i : J, ((B : ℝ)*R x i-A*R y i)^2 = 2*e*(A^2+B^2 : ℝ)^2 := by
      apply mul_left_cancel₀ (by positivity : (e : ℝ) ≠ 0)
      rw [mul_sum]
      have eq (i : J) : (e : ℝ)*((B : ℝ)*R x i-A*R y i)^2 =
          (B * Real.sqrt e*R x i-A * Real.sqrt e*R y i)^2 := by
        rw [show B * Real.sqrt e*R x i-A * Real.sqrt e*R y i =
          Real.sqrt e*((B : ℝ)*R x i-A*R y i) by ring,mul_pow,Real.sq_sqrt (by positivity)]
      simp_rw [eq]
      rw [norm,mul_pow (↑B : ℝ) (Real.sqrt e),mul_pow (↑A : ℝ) (Real.sqrt e),Real.sq_sqrt (by positivity)]
      ring
    apply (Int.cast_injective : Function.Injective (Int.cast : ℤ → ℝ))
    push_cast
    exact real
  intro j h
  exact rows _ _ h (class_row two ne pair odd p hs hp (by omega) pg ex ey j h)

end Perron
end CatLib.Frobenius.Tower
