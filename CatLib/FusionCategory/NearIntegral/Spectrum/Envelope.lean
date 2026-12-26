/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 11:25:36 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Spectrum.Fourth
public import CatLib.FusionCategory.NearIntegral.Spectrum.PairBound

/-! # Bounds on the fourth moment from ordinary central lifts -/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory Limits MonoidalCategory FusionCenter FusionCenter.Restriction
open GrothendieckRing Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
set_option synthInstance.maxHeartbeats 125000
set_option maxHeartbeats 1200000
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
local notation "F" => fusionMultiplicity ℂ z.rep z.rep z.rep

local notation "H" => Module.finrank ℂ (z.rep ⊗ z.rep ⟶ z.rep ⊗ z.rep)

local notation "M" => m^2*N
local notation "P" => (∑ i : L, weight ρ i)
include h


/-- A linear combination of the two moments singles out the trace interval. -/
theorem shifted (t : ℤ) :
    2*N^2*((H : ℤ)-1-(t+2)*F) = ∑ i : L, (A i)^2*K i*(K i-t) := by
  have e := W.exact_moment h
  rw [W.self_dual] at e
  rw [mul_sub,W.fourth_moment h,mul_left_comm _ (t+2),e,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem trace_range (i j : L) (s : E i = D j ∨ E i = -D j) :
    ((A i)^2 = weight ρ i + weight ρ j ∧ K i = M) ∨
    (weight ρ i + weight ρ j = 0 ∧
      (K i = 0 ∨ (K i < M ∧ K i*(K i+3)^2 < (M)^2))) := by
  rw [weight_eq,weight_eq]
  rcases (ordinary_nonneg (ρ:=ρ) i).eq_or_lt with a|a
  · have w := (W.pure h i j s a.symm).2
    right
    letI : Nonempty I := ⟨ρ⟩
    simp [traceValue,← a,w]
  obtain ⟨aa,e⟩ := W.pair_of_pos h i j s a
  have total : m*A i = B i + B j := by omega
  have ma := mul_pos W.mp a
  have eq := (W.trace_eq h i a).2
  rw [e,show m*A i-2*B i = B j - B i by omega] at eq
  by_cases b : B i = 0
  · have c : B j = m*A i := by omega
    left
    refine ⟨by simp [b,c,ma.ne'],?_⟩
    apply mul_right_cancel₀ (pow_ne_zero 2 a.ne')
    rw [b,c,mul_zero,zero_mul,add_zero,sub_zero] at eq
    linear_combination eq
  by_cases c : B j = 0
  · have w : B i = m*A i := by omega
    left
    refine ⟨by rw [ite_eq_right b,ite_eq_left c,zero_add,aa],?_⟩
    apply mul_right_cancel₀ (pow_ne_zero 2 a.ne')
    rw [c,w,mul_zero,add_zero,zero_sub,neg_sq] at eq
    linear_combination eq
  right
  refine ⟨by rw [ite_eq_right b,ite_eq_right c,add_zero],?_⟩
  rcases (W.trace_nonneg h i).eq_or_lt with zero|kp
  · exact Or.inl zero.symm
  have bp : 0 < B i := lt_of_le_of_ne (Int.natCast_nonneg _) (Ne.symm b)
  have cp : 0 < B j := lt_of_le_of_ne (Int.natCast_nonneg _) (Ne.symm c)
  have np := h.mass_positive
  have ne : B i ≠ B j := by
    intro w
    have pos : 0 < K i * ((A i)^2+N*B i*B j) := by positivity
    rw [eq,w,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at pos
    exact lt_irrefl _ pos
  refine Or.inr ⟨?_,bound_trace np bp cp ne a kp total eq (W.pair_bound h i j s a b c ne)⟩
  apply lt_of_mul_lt_mul_right _ (sq_nonneg (A i))
  have pos : 0 < (K i+4)*N*B i*B j := by positivity
  linear_combination eq + pos - N*(m*A i+B i+B j)*total

/-- Any upper bound on intermediate positive traces gives a lower bound
on the total squared dimension of the ordinary central lifts. -/
theorem fourth_bound (t : ℤ)
    (ht : ∀ k : ℤ, 0 < k → k < M → k*(k+3)^2 < (M)^2 → k ≤ t) :
    N*((H : ℤ)-1-(t+2)*F) ≤ m^2*((M)-t)*P := by
  obtain ⟨π,s⟩ := W.signed
  have term (i : L) :
      (A i)^2*K i*(K i-t) ≤ M*((M)-t)*(weight ρ i + weight ρ (π i)) := by
    rcases W.trace_range h i _ (s i) with ⟨w,b⟩|⟨w,b⟩
    · rw [w,b]
      exact le_of_eq (by ring)
    rw [w,mul_zero]
    rcases (W.trace_nonneg h i).eq_or_lt with e|kp
    · rw [← e,mul_zero,zero_mul]
    have q := b.resolve_left kp.ne'
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sq_nonneg _) kp.le)
      (sub_nonpos.mpr (ht _ kp q.1 q.2))
  have v := sum_le_sum (s:=univ) fun i _ => term i
  rw [← W.shifted h t,← mul_sum,sum_add_distrib,Equiv.sum_comp π (weight ρ)] at v
  apply le_of_mul_le_mul_left _ (mul_pos (by decide : (0:ℤ)<2) h.mass_positive)
  linear_combination v

theorem fourth_upper :
    (H : ℤ) ≤ 1+((M)+2)*F := by
  have w := W.fourth_bound h (M) (fun _ _ a _ => a.le)
  rw [sub_self,mul_zero,zero_mul] at w
  exact by linarith [nonpos_of_mul_nonpos_right w h.mass_positive]

theorem lower_bounds :
    m^2*P ≤ N*F ∧ m^2*(M)*P ≤ N*((H : ℤ)-1-2*F) := by
  obtain ⟨π,s⟩ := W.signed
  have term (i : L) :
      M*(weight ρ i + weight ρ (π i)) ≤ (A i)^2*K i ∧
      M*(M)*(weight ρ i + weight ρ (π i)) ≤ (A i)^2*K i*(K i-0) := by
    rcases W.trace_range h i _ (s i) with ⟨w,b⟩|⟨w,_⟩
    · rw [w,b]
      constructor <;> exact le_of_eq (by ring)
    rw [w,mul_zero,mul_zero,sub_zero]
    have kn := W.trace_nonneg h i
    constructor <;> positivity
  have v := sum_le_sum (s:=univ) fun i _ => (term i).1
  have ub := sum_le_sum (s:=univ) fun i _ => (term i).2
  rw [← W.exact_moment h,W.self_dual,← mul_sum,sum_add_distrib,Equiv.sum_comp π (weight ρ)] at v
  rw [← W.shifted h 0,← mul_sum,sum_add_distrib,Equiv.sum_comp π (weight ρ)] at ub
  constructor <;> apply le_of_mul_le_mul_left _ (mul_pos (by decide : (0:ℤ)<2) h.mass_positive)
  · linear_combination v
  · linear_combination ub

/-- Equality in the fourth moment bound detects saturation of the
ordinary part of the cubic moment, with no restriction on the discriminant. -/
theorem fourth_eq_iff :
    (H : ℤ) = 1+((M)+2)*F ↔ N*F = m^2*P := by
  obtain ⟨v,ub⟩ := W.lower_bounds h
  constructor
  · intro hi
    have a := W.fourth_bound h ((M)-1) (fun _ _ l _ => by omega)
    exact le_antisymm (by linear_combination a - N*hi) v
  · intro hi
    refine le_antisymm (W.fourth_upper h) ?_
    apply le_of_mul_le_mul_left _ h.mass_positive
    linear_combination ub + (M)*hi

end Column
end Spectrum
end CatLib.IsNearIntegralAt
