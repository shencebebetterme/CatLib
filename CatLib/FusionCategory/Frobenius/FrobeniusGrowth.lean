/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 16:51:23 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ValuedUltrapower
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! # Reduction by polynomial growth

Use one valuation of the complex sequence field to keep Jordan blocks
of modulus one and kill every geometric progression of modulus less
than one. This valuation is trivial on all constants.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open Filter ValuedDescent IsLocalRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

abbrev U : Ultrafilter ℕ := Ultrafilter.of atTop
abbrev K := Ultra U ℂ

def Slow (x : K) : Prop :=
  ∃ (f : ℕ → ℂ) (d : ℕ), quotient U f = x ∧ ∀ᶠ n in U, ‖f n‖ ≤ (n : ℝ)^d

theorem slow_iff (f : ℕ → ℂ) :
    Slow (quotient U f) ↔ ∃ d : ℕ, ∀ᶠ n in U, ‖f n‖ ≤ (n : ℝ)^d := by
  refine ⟨?_,fun ⟨d,h⟩ => ⟨f,d,rfl,h⟩⟩
  rintro ⟨g,d,e,h⟩
  exact ⟨d,(((quotient_eq U).mp e).and h).mono fun i hi => hi.1 ▸ hi.2⟩

theorem constant (z : ℂ) : Slow (base U z) :=
  ⟨fun _ => z,1,rfl,(show ∀ᶠ n : ℕ in atTop, ‖z‖ ≤ (n:ℝ)^1 by
    simp only [pow_one]
    exact tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)).filter_mono
      (Ultrafilter.of_le _)⟩

theorem two_le : ∀ᶠ n : ℕ in U, (2:ℝ) ≤ (n:ℝ) :=
  (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)).filter_mono
    (Ultrafilter.of_le _)

def ring : ValuationSubring K where
  carrier := {x | Slow x}
  zero_mem' := by simpa using constant 0
  one_mem' := by simpa using constant 1
  add_mem' := by
    rintro _ _ ⟨f,d,rfl,h⟩ ⟨g,e,rfl,t⟩
    refine ⟨f+g,max d e + 1,map_add _ _ _,?_⟩
    filter_upwards [h,t,two_le] with n a b l
    have one : (1:ℝ) ≤ n := le_trans (by norm_num : (1:ℝ) ≤ 2) l
    refine (norm_add_le _ _).trans ((add_le_add
      (a.trans (pow_le_pow_right₀ one (le_max_left d e)))
      (b.trans (pow_le_pow_right₀ one (le_max_right d e)))).trans ?_)
    rw [← two_mul,pow_succ']
    exact mul_le_mul_of_nonneg_right l (by positivity)
  mul_mem' := by
    rintro _ _ ⟨f,d,rfl,h⟩ ⟨g,e,rfl,t⟩
    refine ⟨f*g,d+e,map_mul _ _ _,?_⟩
    filter_upwards [h,t] with n a b
    rw [Pi.mul_apply,norm_mul,pow_add]
    exact mul_le_mul a b (norm_nonneg _) (by positivity)
  neg_mem' := by
    rintro _ ⟨f,d,rfl,h⟩
    refine ⟨-f,d,map_neg _ _,?_⟩
    simpa only [Pi.neg_apply,norm_neg] using h
  mem_or_inv_mem' := by
    intro x
    obtain ⟨f,rfl⟩ := surj U x
    have e : ∀ᶠ n in U, ‖f n‖ ≤ 1 ∨ ‖(f n)⁻¹‖ ≤ 1 :=
      Eventually.of_forall fun n => (le_total ‖f n‖ 1).imp_right fun h => by
        rw [norm_inv]
        exact inv_le_one_of_one_le₀ h
    rcases Ultrafilter.eventually_or.mp e with h|h
    · exact Or.inl ⟨f,0,rfl,by simpa only [pow_zero] using h⟩
    · exact Or.inr ⟨fun n => (f n)⁻¹,0,rfl,by simpa only [pow_zero] using h⟩

abbrev B := ↥ring
abbrev k := ResidueField B

def insert : ℂ →+* B := (base U).codRestrict ring.toSubring constant

def incl : ℂ →+* k := (residue B).comp insert

/-- The value of a sequence in the residue field, when it grows at most polynomially. -/
def Reduces (f : ℕ → ℂ) (z : k) : Prop :=
  ∃ a : B, quotient U f = a.val ∧ residue B a = z

theorem power_mem {z : ℂ} (h : ‖z‖ ≤ 1) : quotient U (fun n => z^n) ∈ ring := by
  refine ⟨_,0,rfl,Eventually.of_forall fun n => ?_⟩
  rw [norm_pow,pow_zero]
  exact pow_le_one₀ (norm_nonneg _) h

theorem small {z : ℂ} (h : ‖z‖ < 1) : Reduces (fun n => z^n) 0 := by
  let a : B := ⟨_,power_mem h.le⟩
  refine ⟨a,rfl,(residue_eq_zero_iff a).mpr ?_⟩
  change ¬ IsUnit a
  rintro ⟨b,hb⟩
  have e : ((b⁻¹ : Bˣ) : B).val * a.val = 1 := by
    rw [← hb]
    exact congrArg Subtype.val b.inv_val
  obtain ⟨f,d,hf,he⟩ := (show Slow _ from ((b⁻¹ : Bˣ) : B).property)
  have eq : quotient U (f * fun n => z^n) = quotient U (fun _ => 1) := by
    rw [map_mul,hf,e]
    exact (map_one (quotient (K := ℂ) U)).symm
  have t := tendsto_pow_const_mul_const_pow_of_lt_one d (norm_nonneg _) h
  obtain ⟨n,⟨hn,en⟩,lt⟩ := ((he.and ((quotient_eq _).mp eq)).and
    ((t.eventually (gt_mem_nhds zero_lt_one)).filter_mono (Ultrafilter.of_le _))).exists
  apply lt.not_ge
  have s := mul_le_mul_of_nonneg_right hn (pow_nonneg (norm_nonneg z) n)
  rw [← norm_pow,← norm_mul,show f n * z ^ n = 1 from en,norm_one,norm_pow] at s
  exact s

end CatLib.Frobenius.Growth
