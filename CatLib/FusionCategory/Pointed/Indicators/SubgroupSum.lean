/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 20:15:39 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Indicators.MoritaPairing

/-! # Indicators of arbitrary subgroup bimodules -/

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

set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
variable (P : SubgroupDatum h)
local notation "D" => GroupTheoreticalCategory h P.H P.ψ P.law
local notation "N" => (Fintype.card G : ℂ)
local notation "J" => (Fintype.card P.H : ℂ)

open SubgroupMaps

/-- The power test and inverse transport on one homogeneous component. -/
def term (M : D) (m : ℤ) (a : G) : ℂ :=
  if p : a^(-m) ∈ P.H then
    ((factor ω a (-m) : ℂˣ) : ℂ)⁻¹ * inverseCharacter (P := P) M a ⟨_,p⟩
  else 0

variable [Fintype (SimpleClass (Center (TwistedGradedVec ω h)))]

include n in
theorem degree_sum (M : D) (m : ℤ) (a : G) :
    (∑ i : L, ∑ x : P.H, (d) i * ((t) i ^ m * fluxCharacter i.rep a x.val) *
      inverseCharacter (P := P) M a x) = (N) * term h P M m a := by
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,twisted_regular_sum h n]
  unfold term
  split
  · rename_i p
    rw [Finset.sum_eq_single (⟨_,p⟩ : P.H)]
    · rw [ite_eq_left rfl,mul_assoc]
    · intro b _ ne
      rw [ite_eq_right (show b.val ≠ a^(-m) from fun e => ne (Subtype.ext e)),zero_mul]
    · simp
  · rename_i p
    rw [mul_zero]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [ite_eq_right (show b.val ≠ a^(-m) from fun e => p (e ▸ b.property)),zero_mul]

omit [Fintype L] in
private theorem distribute (M : D) (l : ℕ) (i : L) :
    ((∑ a : G, ∑ x : P.H, fluxCharacter i.rep a x.val *
      inverseCharacter (P := P) M a x) / J) * (t) i ^ (l+1) * (d) i =
    (∑ a : G, ∑ x : P.H, (d) i * ((t) i ^ (↑(l+1 : ℕ) : ℤ) * fluxCharacter i.rep a x.val) *
      inverseCharacter (P := P) M a x) / J := by
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  simp_rw [Finset.sum_mul, zpow_natCast]
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
  ac_rfl

omit [Fintype L] in
include n in
/-- The full homogeneous sum, with no adaptation requirement on ω or ψ. -/
theorem subgroup_indicator :
    ∃ q : PivotalStructure (D), q.IsSpherical ∧ ∀ (M : D) (l : ℕ),
      LinearMap.trace ℂ _ (cyclicRotationLinear ℂ q (Mᘁ : D) l) =
        (∑ a : G, term h P M (↑(l+1 : ℕ)) a) / J := by
  let := SimpleClass.fintype ℂ (Z)
  obtain ⟨q,hq,e⟩ := subgroup_pairing h P
  refine ⟨q,hq,fun M l => ?_⟩
  apply mul_left_cancel₀ (show (N) ≠ 0 by exact_mod_cast Fintype.card_ne_zero)
  rw [e]
  simp_rw [distribute,← Finset.sum_div]
  rw [Finset.sum_comm]
  simp_rw [degree_sum h n,← Finset.mul_sum,mul_div_assoc]

end CatLib.GroupIndicator
