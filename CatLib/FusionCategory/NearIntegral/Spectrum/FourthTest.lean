/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 11:27:38 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Spectrum.Envelope
public import CatLib.FusionCategory.NearIntegral.CentralIndex

/-! # Detecting intermediate traces and commutativity by a tensor square -/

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


/-- Every trace is an endpoint exactly when the fourth moment is maximal.
For pure exceptional objects the trace function is set to zero. -/
theorem endpoints_iff :
    (∀ i : L, K i = 0 ∨ K i = M) ↔ (H : ℤ) = 1+((M)+2)*F := by
  have s := W.shifted h (M)
  have np := h.mass_positive
  obtain ⟨π,d⟩ := W.signed
  constructor
  · intro e
    rw [sum_eq_zero (s:=univ) (f:=fun i : L => (A i)^2*K i*(K i-(M)) ) (fun i _ => by
      rcases e i with a|a <;> rw [a] <;> ring)] at s
    have q := (mul_eq_zero.mp s).resolve_left (by positivity)
    linarith
  intro new i
  have nz (j : L) : (A j)^2*K j*(K j-(M)) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sq_nonneg _) (W.trace_nonneg h j))
    apply sub_nonpos.mpr
    rcases W.trace_range h j _ (d j) with ⟨_,e⟩|⟨_,e|⟨e,_⟩⟩
    · exact e.le
    · rw [e]; positivity
    · exact e.le
  have eq := (sum_eq_zero_iff_of_nonpos (s:=univ) (fun j _ => nz j)).mp
    (s.symm.trans (by rw [new]; ring)) i (mem_univ _)
  rcases mul_eq_zero.mp eq with a|a
  · rcases mul_eq_zero.mp a with b|b
    · have w := eq_zero_of_pow_eq_zero b
      left
      dsimp only [traceValue]
      rw [ite_eq_left w]
    exact Or.inl b
  exact Or.inr (sub_eq_zero.mp a)

theorem repeated_fourth (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    (b : L) (v : 1 < vacuum b) (t : ℤ) (tM : t ≤ M)
    (ht : ∀ k : ℤ, 0 < k → k < M → k*(k+3)^2 < (M)^2 → k ≤ t) :
    (vacuum b : ℤ)^2*((H : ℤ)-1-(t+2)*F) ≤ m^2*((M)-t) := by
  have l := mul_le_mul_of_nonneg_left (W.fourth_bound h t ht) (sq_nonneg (vacuum b : ℤ))
  have q := mul_le_mul_of_nonneg_left (h.lifted_index irr b v).1
    (mul_nonneg (sq_nonneg m) (sub_nonneg.mpr tM))
  apply le_of_mul_le_mul_left _ h.mass_positive
  linear_combination l + q

omit W [Fintype (SimpleClass (Center C))] h in
private theorem third {k mass : ℤ} (kp : 0 < k) (lt : k < mass) (bound : k*(k+3)^2 < mass^2) :
    3*k < mass := by
  by_contra! q
  have a := pow_le_pow_left₀ (kp.trans lt).le q 2
  nlinarith [mul_nonneg kp.le (sq_nonneg (k-3))]

/-- If the fourth moment reaches half the maximal excess over the
constant and cubic terms then the Grothendieck ring is commutative. -/
theorem commutative_of_fourth (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    (large : m^2*(M) ≤ 2*((H : ℤ)-1-2*F)) :
    IsMulCommutative (GrothendieckRing C) := by
  apply (commutative_iff_multiplicity_free p).mpr
  intro b
  rw [vacuum_induction]
  by_contra! v
  have np := h.mass_positive
  have mp := W.mp
  have mpos : 0 < M := by positivity
  let t := ((M)-1)/3
  have tp : 0 ≤ t := Int.ediv_nonneg (by omega) (by decide)
  have tm : 3*t < M := by unfold t; omega
  have g := W.repeated_fourth h irr b v t (by omega) (by
    intro k kp lt bound
    have := third kp lt bound
    unfold t
    omega)
  have vb : 4 ≤ (vacuum b : ℤ)^2 := by
    have w : (2:ℤ) ≤ vacuum b := by omega
    exact le_trans (by decide : (4:ℤ) ≤ 2^2) (pow_le_pow_left₀ (by decide) w 2)
  have l := mul_le_mul_of_nonneg_left (W.upper h) tp
  have pos := mul_pos (sq_pos_of_pos mp) (sub_pos.mpr tm)
  have q : 0 ≤ (H : ℤ)-1-(t+2)*F := by
    have mt := mul_nonneg (sq_nonneg m) tp
    linarith
  have ub := mul_le_mul_of_nonneg_right vb q
  linarith

end Column
end Spectrum
end CatLib.IsNearIntegralAt
