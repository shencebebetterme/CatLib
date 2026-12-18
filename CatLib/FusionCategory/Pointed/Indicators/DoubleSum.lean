/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 19:57:09 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Indicators.DoublePairing

/-! # The twisted-double indicator summed over all fluxes -/

@[expose] public section
noncomputable section
namespace CatLib.GroupIndicator
open CategoryTheory MonoidalCategory Limits GradedVec TwistedGradedVec FusionCenter
open scoped Classical
attribute [local instance] centerRigid fusionCategory_center Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {G : Type} [Group G] [Fintype G] {ω : G → G → G → ℂˣ}
    (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
local notation "T" => TwistedGradedVec ω h
local notation "Z" => Center (T)
local notation "L" => SimpleClass (Z)
set_option quotPrecheck false in
local notation "d" => fun i : L => ribbonTrace ℂ (centerRibbon h) i.rep (𝟙 _)
local notation "t" => twistScalar ℂ (centerRibbon h)
local notation "θ" => doubleTheta ω

set_option quotPrecheck false in
local notation "P" => (centerRibbon h).toBraidingTwist.toPivotal
local notation "γ" => conjugationCochain ω
local notation "N" => (Fintype.card G : ℂ)
set_option maxHeartbeats 650000

/-- The factor γ⁻¹ is the correction in Schauenburg's erratum. -/
def doubleTerm (W : Z) (m : ℤ) (g x : G) : ℂ :=
  if (g*x)^m = x^m then
    ((factor ω x m / factor ω (g*x) m : ℂˣ) : ℂ) * (γ (x^m) g x : ℂ)⁻¹ *
      inverseFluxCharacter W g (x^m)
  else 0

variable [Fintype (SimpleClass (Center (TwistedGradedVec ω h)))]

def summand (W : Z) (m : ℤ) (i j : L) (g x s : G) : ℂ :=
  ((d) i * ((t) i ^ m * inverseFluxCharacter i.rep x s)) *
  ((d) j * ((t) j ^ (-m) * fluxCharacter j.rep (g*x) s)) *
    ((γ s g x : ℂ)⁻¹ * inverseFluxCharacter W g s)

include n in
theorem local_sum (W : Z) (m : ℤ) (g x : G) :
    (∑ s : G, ∑ i : L, ∑ j : L, summand h W m i j g x s) =
      (N)^2 * doubleTerm h W m g x := by
  have e (s : G) :
      ∑ i : L, ∑ j : L, summand h W m i j g x s =
      (if s = x^m then (N) * ((factor ω x m : ℂˣ) : ℂ) else 0) *
      (if s = (g*x)^m then (N) * ((factor ω (g*x) m : ℂˣ) : ℂ)⁻¹ else 0) *
        ((γ s g x : ℂ)⁻¹ * inverseFluxCharacter W g s) := by
    simp only [summand,← Finset.sum_mul,← Finset.mul_sum, inverse_regular_sum h n,
      twisted_regular_sum h n,neg_neg]
  simp_rw [e]
  rw [Finset.sum_eq_single (x^m)]
  · rw [ite_eq_left rfl,doubleTerm]
    split
    · rename_i he
      rw [ite_eq_left he.symm,Units.val_div_eq_div_val,div_eq_mul_inv]
      ring
    · rename_i he
      rw [ite_eq_right (Ne.symm he),mul_zero,zero_mul,mul_zero]
  · intro s _ ne
    rw [ite_eq_right ne,zero_mul,zero_mul]
  · simp

omit [Fintype L] in
theorem pairing_sum (W : Z) (l : ℕ) (i j : L) :
    (Module.finrank ℂ (j.rep ⟶ W ⊗ i.rep) : ℂ) *
      ((t) i ^ (l+1) / (t) j ^ (l+1)) * ((d) i * (d) j) =
      (∑ g : G, ∑ x : G, ∑ s : G, summand h W (↑(l+1 : ℕ)) i j g x s) / N := by
  rw [hom_product,div_mul_eq_mul_div,div_mul_eq_mul_div]
  simp_rw [Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun s _ => ?_
  rw [summand,zpow_neg,zpow_natCast,zpow_natCast,div_eq_mul_inv]
  dsimp only
  ac_rfl

theorem commute_sums {I A : Type*} [Fintype I] [Fintype A] (f : I → I → A → A → A → ℂ) :
    ∑ i, ∑ j, ∑ a, ∑ b, ∑ c, f i j a b c = ∑ a, ∑ b, ∑ c, ∑ i, ∑ j, f i j a b c := by
  have e (u : I → A → A → A → ℂ) :
      ∑ i, ∑ a, ∑ b, ∑ c, u i a b c = ∑ a, ∑ b, ∑ c, ∑ i, u i a b c := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
  simp_rw [e (f _)]
  exact e (fun i a b c => ∑ j, f i j a b c)

include n in
/-- The indicator before collecting conjugate fluxes. -/
theorem double_sum (a : L) (l : ℕ) :
    LinearMap.trace ℂ _ (cyclicRotationLinear ℂ (P) (a.repᘁ : Z) l) =
      (∑ g : G, ∑ x : G, doubleTerm h a.rep (↑(l+1 : ℕ)) g x) / N := by
  have hn : (N) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  apply mul_left_cancel₀ (pow_ne_zero 2 hn)
  rw [modular_pairing h]
  simp_rw [pairing_sum, ← Finset.sum_div]
  rw [commute_sums (summand h a.rep (↑(l+1 : ℕ)))]
  simp_rw [local_sum h n,← Finset.mul_sum,mul_div_assoc]

end CatLib.GroupIndicator
