/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 08:26:39 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Spectrum.Cubic

/-! # Bounding an intermediate trace by the contribution of its pair -/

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

def boundedCandidates (M : ℤ) : Finset ℤ :=
  (candidates M).filter fun k => k*(k+3)^2 < M^2

private theorem gap {b c k : ℤ} (bp : 0 < b) (lt : b < c) (kp : 0 < k)
    (h : k*b*c < (c-b)^2) : k+3 ≤ b+c := by
  have cp := bp.trans lt
  have r : (k+1)*b < c := by
    apply lt_of_mul_lt_mul_right _ cp.le
    nlinarith [mul_lt_mul_of_pos_left lt bp]
  nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ b by omega) (by omega : 0 ≤ k+1)]

theorem bound_trace {nn m a b c k : ℤ} (np : 0 < nn) (bp : 0 < b) (cp : 0 < c)
    (ne : b ≠ c) (ap : 0 < a) (kp : 0 < k) (total : m*a = b+c)
    (eq : k*(a^2 + nn*b*c) = nn*(c-b)^2) (h : a^2*k < nn^2*m^2) :
    k*(k+3)^2 < (m^2*nn)^2 := by
  have l : k*b*c < (c-b)^2 := by
    apply lt_of_mul_lt_mul_left _ np.le
    have pos : 0 < k*a^2 := by positivity
    linear_combination eq + pos
  have p : k+3 ≤ b+c := by
    rcases lt_or_gt_of_ne ne with r|r
    · exact gap bp r kp l
    rw [add_comm b c]
    exact gap cp r kp (by linear_combination l)
  have mp : m ≠ 0 := by intro e; rw [e,zero_mul] at total; omega
  have v := mul_lt_mul_of_pos_left h (sq_pos_of_ne_zero mp)
  have w := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by omega) p 2) kp.le
  rw [← total] at w
  linear_combination v + w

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
include W

local notation "K" => fun i : L => traceValue N m (A i) (B i)
include h

/-- The two columns have the same weight in the exact moment. The z
column contributes separately when both exceptional coefficients are positive. -/
theorem pair_bound (i j : L) (s : E i = D j ∨ E i = -D j) (a : 0 < A i)
    (b : B i ≠ 0) (c : B j ≠ 0) (ne : B i ≠ B j) :
    (A i)^2 * K i < N^2*m^2 := by
  obtain ⟨aa,e⟩ := W.pair_of_pos h i j s a
  have ij : i ≠ j := fun eq => ne (congrArg (fun y => B y) eq)
  have iz : i ≠ z := by
    rintro rfl
    rw [(W.masses h).1,(W.masses h).2,mul_one,sub_self] at e
    exact c e.symm
  have jz : j ≠ z := by
    rintro rfl
    rw [aa,(W.masses h).1,(W.masses h).2,mul_one] at e
    exact b (by omega)
  have ke : (A j)^2 * K j = (A i)^2 * K i := by
    simp only [traceValue,← aa,← e]
    rw [show m*A i-(m*A i-B i) = B i by ring,
      show m*A i-2*(m*A i-B i) = -(m*A i-2*B i) by ring,neg_sq,
      show N*(m*A i-B i)*B i = N*B i*(m*A i-B i) by ring]
  have q := sum_le_sum_of_subset_of_nonneg (subset_univ ({i,j,z} : Finset L))
    (f:=fun y => (A y)^2 * K y) (fun y _ _ => mul_nonneg (sq_nonneg _) (W.trace_nonneg h y))
  rw [sum_insert (by simp [ij,iz]),sum_pair jz,ke,W.contribution h,← W.exact_moment h,W.self_dual] at q
  have v := mul_le_mul_of_nonneg_left (W.upper h) (show 0 ≤ 2*N^2 by positivity)
  have t := mul_pos (sq_pos_of_pos W.mp) h.mass_positive
  linarith

theorem bounded (i j : L) (s : E i = D j ∨ E i = -D j) (a : 0 < A i)
    (b : B i ≠ 0) (c : B j ≠ 0) (ne : B i ≠ B j) {k : ℤ}
    (hk : k ∈ candidates (m^2*N)) (ev : (E i/D i)^2-((k:ℂ)+2)*(E i/D i)+1 = 0) :
    k ∈ boundedCandidates (m^2*N) := by
  obtain ⟨eq,ratio⟩ := W.trace_eq h i a
  have ke : k = K i := by
    apply Int.cast_injective (α:=ℂ)
    rw [← eq]
    have nd := W.nz i
    have nz : E i ≠ 0 := mul_ne_zero (W.nz z) ((map_ne_zero W.σ).mpr nd)
    have l := div_ne_zero nz nd
    rw [← inv_div (E i) (D i)]
    apply mul_left_cancel₀ l
    rw [mul_sub,mul_add,mul_inv_cancel₀ l]
    linear_combination -ev
  subst k
  refine mem_filter.mpr ⟨hk,?_⟩
  have e := (W.pair_of_pos h i j s a).2
  have pos : 0 < B i := lt_of_le_of_ne (Int.natCast_nonneg _) b.symm
  have pos' : 0 < B j := lt_of_le_of_ne (Int.natCast_nonneg _) c.symm
  refine bound_trace h.mass_positive pos pos' ne a (mem_Ioo.mp (mem_filter.mp hk).1).1
    (show m*A i = B i+B j by linear_combination e) ?_ (W.pair_bound h i j s a b c ne)
  rw [← e,show m*A i-B i-B i = m*A i-2*B i by ring]
  exact ratio

end Column
end Spectrum
end CatLib.IsNearIntegralAt
