/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 08:54:45 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Spectrum.RowRestriction
public import CatLib.FusionCategory.NearIntegral.Spectrum.SharedPrimes

/-! # Denominators of pure summands of the Galois square -/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory Limits MonoidalCategory FusionCenter FusionCenter.Restriction
open GrothendieckRing Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
set_option synthInstance.maxHeartbeats 125000
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
open InducedUnit CharacterProjector SelfDualSphericalization
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {ρ : SimpleClass C} (h : IsNearIntegralAt ℂ ρ)
local notation "I" => SimpleClass C
local notation "L" => SimpleClass (Center C)
local notation "κ" => fusionMultiplicity ℂ ρ.rep ρ.rep ρ.rep
local notation "n" => (fun i : I => (fusionMultiplicity ℂ (SimpleClass.rep i) ρ.rep ρ.rep : ℤ))
local notation "N" => (∑ i ∈ univ.erase ρ, n i ^ 2 : ℤ)
variable (p : PivotalStructure C)
local notation "x" => pivotalDimension ℂ p ρ.rep

attribute [local instance] FusionCategory.center BraidedFusionCategory.ofExisting
variable [Fintype (SimpleClass (Center C))]

set_option quotPrecheck false
local notation "G" => (∑ i : I, pivotalDimension ℂ p i.rep ^ 2)


namespace Spectrum
open ModularDimension
variable {p} {m : ℤ} {z : SimpleClass (Center C)}
local notation "A" => fun j : SimpleClass (Center C) => ordinaryMass ρ (SimpleClass.rep j).1
local notation "B" => fun j : SimpleClass (Center C) => (coeff j ρ : ℤ)
local notation "D" => fun j : SimpleClass (Center C) => pivotalDimension ℂ p (SimpleClass.rep j).1
local notation "u" => fusionUnitClass (C:=Center C) ℂ


namespace Column
variable (W : Column ρ p m z)
local notation "r" => ribbonCenterOfSpherical ℂ p W.hs
local notation "E" => fun j : SimpleClass (Center C) => D z * W.σ (D j)
local notation "S" => (r).sMatrix ℂ
local notation "P" => (∑ i : L, weight ρ i)
include W

local notation "K" => fun i : L => traceValue N m (A i) (B i)
local notation "F" => fusionMultiplicity ℂ z.rep z.rep z.rep
local notation "M" => m^2*N
include h

local notation "Z" => fun i j : L =>
  (fusionMultiplicity ℂ z.rep (SimpleClass.rep i) (SimpleClass.rep j) : ℤ)
local notation "Y" => fun i j l : L =>
  (fusionMultiplicity ℂ (SimpleClass.rep i) (SimpleClass.rep j) (SimpleClass.rep l) : ℤ)
local notation "dual" => fusionDualClass (C:=Center C) ℂ

local notation "g" => fun j : L => Z z j
local notation "ps" => (∑ j : L, if A j = 0 then g j ^ 2 else 0)

theorem pure_square_divides (sf : Squarefree (m^2*N+4)) (odd : Odd N)
    (j : L) (a : A j = 0) : B j ^ 2 ∣ N := by
  have q := W.pure_dvd h j a
  have bn : B j ∣ N := sf.dvd_of_squarefree_of_mul_dvd_mul_left (by rw [← sq]; exact q)
  have cp : IsCoprime N 2 := by
    obtain ⟨k,e⟩ := odd
    exact ⟨1,-k,by linear_combination e⟩
  have cop : IsCoprime (B j ^ 2) (m^2*N+4) := by
    have d : IsCoprime (B j) 2 := cp.of_isCoprime_of_dvd_left bn
    apply IsCoprime.pow_left
    obtain ⟨z₀,y,e⟩ : IsCoprime (B j) 4 := by
      convert d.pow_right («n»:=2) using 1
      norm_num
    obtain ⟨t,et⟩ := bn
    refine ⟨z₀-y*m^2*t,y,?_⟩
    rw [et]
    linear_combination e
  exact cop.dvd_of_dvd_mul_right q

omit W h [Fintype (SimpleClass C)] [Fintype (SimpleClass (Center C))] in
/-- After clearing the denominator of the rank-one correction, a
nonintegral entry forces a contribution to the squared row norm. -/
theorem denominator_distance {a b nn m f l k w : ℤ}
    (np : 0 < nn) (mp : 0 < m) (mass : nn*f = m^2*l)
    (da : a^2 ∣ nn) (db : b^2 ∣ nn) (nd : ¬ nn ∣ l^2*a^2)
    (eq : m*k = f*b) :
    a^2*k^2 ≤ l^2*(m*w-a*k)^2 := by
  have dvd : a*b ∣ nn := by
    apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    rw [mul_pow,sq nn]
    exact mul_dvd_mul da db
  obtain ⟨t,te⟩ := dvd
  have ne : t*w - l ≠ 0 := by
    intro e
    apply nd
    obtain ⟨c,ec⟩ := db
    refine ⟨w^2*c,?_⟩
    rw [← sub_eq_zero.mp e,← mul_assoc]
    apply mul_left_cancel₀ np.ne'
    calc
      _ = nn * (t*w)^2*a^2 := by ring
      _ = (a*b*t)^2*w^2*c := by rw [ec]; ring
      _ = _ := by rw [← te]; ring
  have q : t*(a*k) = m*l := by
    apply mul_left_cancel₀ mp.ne'
    linear_combination a*t*eq - f*te + mass
  have w1 : 1 ≤ (t*w-l)^2 := by have := sq_pos_of_ne_zero ne; omega
  have e : a*k*(t*w-l) = l*(m*w-a*k) := by linear_combination w*q
  calc
    _ ≤ (a*k)^2*(t*w-l)^2 := by rw [mul_pow]; exact le_mul_of_one_le_right (by positivity) w1
    _ = _ := by rw [← mul_pow,e,mul_pow]

theorem scaled_denominator {U : ClosedSimpleClasses ℂ C} (mem : ∀ i, U.mem i ↔ i ≠ ρ)
    (mass : N*(F:ℤ) = m^2*P) {d l : ℤ} (dp : 0 < d) (eq : d*(F:ℤ) = m^2*l)
    (bound : ∀ j : L, (U.tensorPreimage (Center.forget C)).centralizer.mem j →
      A j = 0 → B j ^ 2 ∣ d)
    (i : L) (hi : (U.tensorPreimage (Center.forget C)).centralizer.mem i) (a : A i = 0) :
    d ∣ l^2*B i^2 ∨ B i^2*ps ≤ l^2*m^2 := by
  refine or_iff_not_imp_left.mpr fun nd => ?_
  let t (j : L) := (m * Z i j - B i * g j)^2
  have w : ∑ j ∈ univ.erase (u), t j = m^2 :=
    W.row_norm_erase h mem mass i hi (W.pure_ne h i a).2
  have term (j : L) (ju : j ∈ univ.erase (u)) :
      B i^2 * (if A j = 0 then g j ^ 2 else 0) ≤ l^2 * t j := by
    have pos := mul_nonneg (sq_nonneg l) (show 0 ≤ t j from sq_nonneg _)
    split_ifs with aj
    · by_cases ne : g j = 0
      · rw [ne,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero]
        exact pos
      have hj := (U.tensorPreimage (Center.forget C)).centralizer.mul z z j
        (W.generates mem) (W.generates mem) (by dsimp only at ne; exact_mod_cast ne)
      exact denominator_distance (w:=Z i j) dp W.mp eq (bound i hi a) (bound j hj aj) nd
        (W.scaled_coefficient h mass j (mem_erase.mp ju).1 ne)
    · rw [mul_zero]
      exact pos
  have e := sum_le_sum term
  rw [← mul_sum,← mul_sum,w] at e
  have au : A (u) ≠ 0 := fun a0 => (W.pure_ne h (u) a0).1 rfl
  rw [← sum_erase_add _ _ (mem_univ (u)),ite_eq_right au,add_zero]
  exact e

theorem pure_denominator (sf : Squarefree (m^2*N+4)) (odd : Odd N)
    (i : L) (a : A i = 0) (gi : g i ≠ 0) :
    N ∣ P^2*B i^2 ∨ B i^2*ps ≤ P^2*m^2 := by
  obtain ⟨U,mem⟩ := id h
  have mass := (W.square_coefficient_iff h mem).mp (W.square_coefficient h mem (W.extreme h sf))
  have hi := (U.tensorPreimage (Center.forget C)).centralizer.mul z z i
    (W.generates mem) (W.generates mem) (by dsimp only at gi; exact_mod_cast gi)
  exact W.scaled_denominator h mem mass h.mass_positive mass
    (fun j _ aj => W.pure_square_divides h sf odd j aj) i hi a

omit W h [Fintype (SimpleClass C)] [Fintype (SimpleClass (Center C))] in
private theorem denominator_bound {m nn f l t : ℤ}
    (np : 0 < nn) (fp : 0 < f) (lp : 0 < l) (le : 3*l ≤ nn)
    (mass : nn*f = m^2*l) (lower : f*(m^2*nn+3 - f*l) ≤ 2*t)
    (large : 3*l ≤ m^2) : l^2*m^2 < t := by
  have small : 3*f ≤ m^2 := by
    apply le_of_mul_le_mul_left _ np
    linear_combination 3*mass + m^2*le
  have ul := mul_le_mul_of_nonneg_left (show l ≤ nn by omega) fp.le
  have v := mul_le_mul_of_nonneg_right small np.le
  have w : 2*(m^2*l)*m^2 < 6*t := by
    linear_combination 3*lower + 3*f*ul + f*v + 9*fp - 2*m^2*mass
  have y := mul_le_mul_of_nonneg_right large (mul_nonneg lp.le (sq_nonneg m))
  nlinarith only [y,w,sq_nonneg (l*m)]

theorem pure_index (sf : Squarefree (m^2*N+4)) (odd : Odd N)
    (le : 3*P ≤ N) (large : 3*P ≤ m^2)
    (i : L) (a : A i = 0) (gi : g i ≠ 0) :
    N ∣ P^2*B i^2 := by
  obtain ⟨U,mem⟩ := id h
  have mass := (W.square_coefficient_iff h mem).mp (W.square_coefficient h mem (W.extreme h sf))
  have fp : (0:ℤ) < F := by exact_mod_cast W.positive h
  have lp : 0 < P :=
    pos_of_mul_pos_right (mass ▸ mul_pos h.mass_positive fp : 0 < m^2 * P) (sq_nonneg _)
  have w := denominator_bound h.mass_positive fp lp le mass (W.pure_estimate h mass) large
  apply (W.pure_denominator h sf odd i a gi).resolve_right
  have bi : B i ≠ 0 := by
    intro e
    apply W.nz i
    rw [show D i = _ from decomp h p i,a,e]; simp
  have ul : 1 ≤ B i ^ 2 := by have := sq_pos_of_ne_zero bi; omega
  exact (w.trans_le (le_mul_of_one_le_left (le_trans (by positivity) w.le) ul)).not_ge

end Column
end Spectrum
end CatLib.IsNearIntegralAt
