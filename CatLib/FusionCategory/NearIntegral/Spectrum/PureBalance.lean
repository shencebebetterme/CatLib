/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 22:19:01 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Spectrum.PureProducts
public import CatLib.FusionCategory.NearIntegral.Spectrum.SquareCoefficient

/-! # Sum of squared multiplicities of pure exceptional simples -/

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
include W

local notation "K" => fun i : L => traceValue N m (A i) (B i)

local notation "J" => fun i : L => m*A i-B i
include h


local notation "F" => (fusionMultiplicity ℂ z.rep z.rep z.rep : ℤ)
local notation "R" => ∑ i : L, if A i = 0 then B i ^ 2 else 0
local notation "M" => (m^2*N)

theorem ordinary_squares : ∑ i : L, A i ^ 2 = 2*N^2 := by
  have t (i : L) : A i ^ 2 = ∑ j ∈ univ.erase ρ, A i * (coeff i j : ℤ) * n j := by
    rw [sq]
    simp_rw [mul_assoc,← mul_sum]
    rfl
  simp_rw [t]
  rw [sum_comm]
  simp_rw [← sum_mul]
  calc
    _ = ∑ j ∈ univ.erase ρ, 2*N*n j ^ 2 := by
      refine sum_congr rfl fun j hj => ?_
      rw [W.total h j (mem_erase.mp hj).1]
      ring
    _ = _ := by rw [← mul_sum]; ring

private theorem balance_term (i : L) :
    N * (4 * (if A i = 0 then B i ^ 2 else 0) + K i * B i * J i) =
    M * A i ^ 2 - A i ^ 2 * K i - 4*N*(J i * B i) := by
  rcases (ordinary_nonneg (ρ:=ρ) i).eq_or_lt with a|a
  · have t : K i = 0 := by simp [traceValue,← a]
    rw [t,ite_eq_left a.symm]
    dsimp only
    rw [show ordinaryMass ρ i.rep.1 = 0 from a.symm]
    ring
  rw [ite_eq_right a.ne']
  linear_combination (W.trace_eq h i a).2

/-- The entire deficit in the pure square sum comes from mixed
constituents with strictly intermediate trace. -/
theorem pure_balance :
    4*R + ∑ i : L, K i * B i * J i = 2*N*(M+4-F) := by
  have e := sum_congr (rfl : (univ : Finset L) = univ) fun i _ => W.balance_term h i
  have q := W.exact_moment h
  rw [W.self_dual] at q
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_sub_distrib,sum_sub_distrib,← mul_sum,
    ← mul_sum,W.ordinary_squares h,← q,W.mixed_total h] at e
  apply mul_left_cancel₀ h.mass_positive.ne'
  linear_combination e

private theorem defect_nonneg (i : L) : 0 ≤ K i * B i * J i := by
  rcases (ordinary_nonneg (ρ:=ρ) i).eq_or_lt with a|a
  · simp [traceValue,← a]
  obtain ⟨π,s⟩ := W.signed
  rw [show J i = _ from (W.pair_of_pos h i _ (s i) a).2]
  exact mul_nonneg (mul_nonneg (W.trace_nonneg h i) (Int.natCast_nonneg _)) (Int.natCast_nonneg _)

theorem pure_upper : 2*R ≤ N*(M+4-F) := by
  have t := W.pure_balance h
  have q := sum_nonneg (s:=univ) fun i _ => W.defect_nonneg h i
  linarith only [t,q]

omit W h [Fintype (SimpleClass (Center C))] in
private theorem trace_aux {a b c k nn mm : ℤ} (ap : 0 < a) (np : 0 < nn) (mp : 0 ≤ mm)
    (t : nn*(k*b*c) = mm*a^2 - a^2*k - 4*nn*(c*b)) :
    k*b*c = 0 ↔ k = 0 ∨ k = mm := by
  constructor
  · intro eq
    rcases mul_eq_zero.mp eq with l|l
    · rcases mul_eq_zero.mp l with q|w
      · exact Or.inl q
      right
      rw [w] at t
      apply mul_right_cancel₀ (pow_ne_zero 2 ap.ne')
      linear_combination t
    right
    rw [l] at t
    apply mul_right_cancel₀ (pow_ne_zero 2 ap.ne')
    linear_combination t
  · rintro (q|q)
    · rw [q,zero_mul,zero_mul]
    rw [q] at t ⊢
    apply mul_left_cancel₀ (mul_pos np (show 0 < mm+4 by omega)).ne'
    linear_combination mm*t

private theorem zero_defect (i : L) :
    K i * B i * J i = 0 ↔ K i = 0 ∨ K i = M := by
  rcases (ordinary_nonneg (ρ:=ρ) i).eq_or_lt with a|a
  · have eq : K i = 0 := by simp only [traceValue,← a,ite_true]
    exact iff_of_true (by rw [eq,zero_mul,zero_mul]) (Or.inl eq)
  have t := W.balance_term h i
  simp only [ite_eq_right a.ne',mul_zero,zero_add] at t
  exact trace_aux (mm:=M) (k:=K i) (b:=B i) (c:=J i) a h.mass_positive (mul_nonneg (sq_nonneg _) h.mass_positive.le) t

theorem pure_upper_iff :
    2*R = N*(M+4-F) ↔ N*F = m^2 * ∑ i : L, weight ρ i := by
  rw [← W.fourth_eq_iff h,← W.endpoints_iff h]
  simp_rw [← W.zero_defect h]
  have q := sum_eq_zero_iff_of_nonneg (s:=univ) (fun i _ => W.defect_nonneg h i)
  simp only [mem_univ,forall_const] at q
  rw [← q]
  have t := W.pure_balance h
  constructor <;> intro e <;> linarith only [e,t]

theorem pure_exact (sf : Squarefree (M+4)) : 2*R = N*(M+4-F) := by
  rw [W.pure_upper_iff h,← W.fourth_eq_iff h,← W.endpoints_iff h]
  intro i
  rcases (ordinary_nonneg (ρ:=ρ) i).eq_or_lt with a|a
  · exact Or.inl (by simp only [traceValue,← a,ite_true])
  rw [← W.zero_defect h]
  rcases W.extreme h sf i a with b|b|b
  · simp only [b,mul_zero,zero_mul]
  · rw [show J i = 0 from b,mul_zero]
  have eq : m*A i-2*B i = 0 := by linear_combination -b
  have kt : K i = 0 := by simp only [traceValue,eq,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,Int.zero_ediv,ite_self]
  rw [kt,zero_mul,zero_mul]

theorem lift_count (sf : Squarefree (N*(M+4))) :
    2*((univ.filter fun i : L => Nonempty (ρ.rep ≅ i.rep.1)).card : ℤ) = N*(M+4-F) := by
  rw [← W.pure_exact h sf.of_mul_right,← sum_boole]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  by_cases a : A i = 0
  · rw [ite_eq_left a,ite_eq_left (W.pure_lift h sf i a)]
    dsimp only
    rw [W.pure_one h sf i a]
    simp
  have no : ¬ Nonempty (ρ.rep ≅ i.rep.1) := by
    rintro ⟨e⟩
    apply a
    apply (W.independent (a:=A i) (b:=B i) (c:=0) (d:=1) ?_).1
    rw [← show D i = _ from decomp h p i,Int.cast_zero,Int.cast_one,one_mul,zero_add]
    exact congrArg (TensorCategory.unitEndEquiv (k:=ℂ) (C:=C)).symm (pivotalDimension_iso p e.symm)
  rw [ite_eq_right no,ite_eq_right a]

end Column
end Spectrum

open Spectrum
include h

/-- Count all inequivalent lifts directly from the ordinary central
mass, eliminating the choice of the Galois partner. -/
theorem exceptional_lift_count (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    {m : ℤ} (km : (κ : ℤ) = m*N) (sf : Squarefree ((κ : ℤ)^2+4*N)) :
    2*((univ.filter fun i : L => Nonempty (ρ.rep ≅ i.rep.1)).card : ℤ) +
      m^2 * ∑ i : L, Column.weight ρ i = (κ : ℤ)^2+4*N := by
  obtain ⟨p,hs⟩ := h.spherical_and_pseudoUnitary_conjugate.1
  obtain ⟨z,⟨W⟩⟩ := exists_column h hs irr km
  rw [km,show (m*N)^2+4*N=N*(m^2*N+4) by ring] at sf ⊢
  rw [W.lift_count h sf,← (W.pure_upper_iff h).mp (W.pure_exact h sf.of_mul_right)]
  ring

theorem exceptional_lift_count_minimal (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    (km : (κ : ℤ) = N) (sf : Squarefree ((κ : ℤ)^2+4*N)) :
    2*((univ.filter fun i : L => Nonempty (ρ.rep ≅ i.rep.1)).card : ℤ) = N*(N+3) := by
  obtain ⟨p,hs⟩ := h.spherical_and_pseudoUnitary_conjugate.1
  obtain ⟨z,⟨W⟩⟩ := exists_column h hs irr (m:=1) (km.trans (one_mul _).symm)
  rw [km,show N^2+4*N=N*((1:ℤ)^2*N+4) by ring] at sf
  rw [W.lift_count h sf,(W.minimal h rfl).1, Nat.cast_one]
  ring

end CatLib.IsNearIntegralAt
