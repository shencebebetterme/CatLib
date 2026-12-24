/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 08:36:16 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Spectrum.PureEstimate
public import CatLib.FusionCategory.NearIntegral.Spectrum.SquareLower

/-! # Nonzero distances force small pure mass -/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory Limits MonoidalCategory FusionCenter FusionCenter.Restriction
open GrothendieckRing Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
set_option synthInstance.maxHeartbeats 125000
set_option maxHeartbeats 450000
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

omit W h [Fintype (SimpleClass C)] [Fintype (SimpleClass (Center C))] in
private theorem distance_aux {a b m f nn l k : ℤ}
    (fp : 0 < f) (small : 4*f ≤ m^2)
    (ca : IsCoprime m a) (cb : IsCoprime m b) (bound : b^2 ≤ nn)
    (eq : m*k = f*b) :
    m^2 * k^2 ≤ f^2 * nn * (m*l-a*k)^2 := by
  have ne : m*l-a*k ≠ 0 := by
    intro bad
    have dvd : m^2 ∣ f * (a*b) := ⟨l,by linear_combination -a*eq - m*bad⟩
    have le := Int.le_of_dvd fp ((ca.mul_right cb).pow_left.dvd_of_dvd_mul_right dvd)
    omega
  have sq1 : 1 ≤ (m*l-a*k)^2 := by
    have := sq_pos_of_ne_zero ne
    omega
  rw [← mul_pow,eq,mul_pow]
  exact (mul_le_mul_of_nonneg_left bound (sq_nonneg f)).trans
    (le_mul_of_one_le_right (mul_nonneg (sq_nonneg _) ((sq_nonneg b).trans bound)) sq1)

theorem pure_distance (mass : N * (F : ℤ) = m^2*P)
    (small : 4*(F : ℤ) ≤ m^2)
    (bounded : ∀ j : L, A j = 0 → g j ≠ 0 → IsCoprime m (B j) ∧ B j ^ 2 ≤ N) :
    ps ≤ (F : ℤ)^2 * N := by
  obtain ⟨i,a,gi⟩ := W.pure_occurs h
  obtain ⟨U,mem⟩ := id h
  have hi := (U.tensorPreimage (Center.forget C)).centralizer.mul z z i
    (W.generates mem) (W.generates mem) (by dsimp only at gi; exact_mod_cast gi.ne')
  let t (j : L) := (m * Z i j - B i * g j)^2
  have w : ∑ j ∈ univ.erase (u), t j = m^2 :=
    W.row_norm_erase h mem mass i hi (W.pure_ne h i a).2
  have fp : (0:ℤ) < F := by exact_mod_cast W.positive h
  have term (j : L) (ju : j ∈ univ.erase (u)) :
      m^2 * (if A j = 0 then g j ^ 2 else 0) ≤ (F : ℤ)^2 * N * t j := by
    have pos := mul_nonneg (mul_nonneg (sq_nonneg (F : ℤ)) h.mass_positive.le)
      (show 0 ≤ t j from sq_nonneg _)
    split_ifs with aj
    · by_cases ne : g j = 0
      · rw [ne,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero]
        exact pos
      obtain ⟨co,le⟩ := bounded j aj ne
      exact distance_aux (l:=Z i j) fp small (bounded i a gi.ne').1 co le
        (W.scaled_coefficient h mass j (mem_erase.mp ju).1 ne)
    · rw [mul_zero]
      exact pos
  have e := sum_le_sum term
  rw [← mul_sum,← mul_sum,w,mul_comm _ (m^2)] at e
  have au : A (u) ≠ 0 := fun a0 => (W.pure_ne h (u) a0).1 rfl
  rw [← sum_erase_add _ _ (mem_univ (u)),ite_eq_right au,add_zero]
  exact le_of_mul_le_mul_left e (sq_pos_of_pos W.mp)

end Column
end Spectrum
end CatLib.IsNearIntegralAt
