/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 20:21:50 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Indicators.SubgroupConjugation
public import CatLib.FusionCategory.Pointed.Indicators.StabilizerGauge

/-! # Stabilizer character formulas for group-theoretical indicators -/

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

open GroupTheoreticalCategory SubgroupMaps
local notation "S" => stabilizerAt P.H

omit [Fintype G] in
theorem power_mem (g : G) (x : P.H) (m : ℤ) (p : (g*x.val)^m ∈ P.H) :
    (⟨_,p⟩ : P.H) ∈ S g := by
  change g⁻¹*(g*x.val)^m*g ∈ P.H
  have e : g⁻¹*(g*x.val)^m*g = x.val*(g*x.val)^m*x.val⁻¹ := by
    calc
      _ = g⁻¹*((g*x.val)^m*(g*x.val))*x.val⁻¹ := by group
      _ = _ := by rw [← (Commute.self_zpow _ m).eq,← mul_assoc g⁻¹,inv_mul_cancel_left]
  rw [e]
  exact P.H.mul_mem (P.H.mul_mem x.property p) (P.H.inv_mem x.property)

/-- For r = gx, r⁻ᵐ ∈ H already implies r⁻ᵐ ∈ S. The character is
the trace of the projective action on the single fiber M_g. -/
def weightedTerm (M : D) (g : G) (m : ℤ) (x : P.H) (weight : S g → ℂˣ) : ℂ :=
  if p : (g*x.val)^(-m) ∈ P.H then
    let s : S g := ⟨_,power_mem h P g x (-m) p⟩
    (((factor ω (g*x.val) (-m))⁻¹ * weight s : ℂˣ) : ℂ) * character (P := P) M g s
  else 0

theorem term_weight (M : D) (g : G) (m : ℤ) (x : P.H) (weight : S g → ℂˣ)
    (he : ∀ s : S g, g*x.val*s.val.val=s.val.val*(g*x.val) →
      correction (P := P) g x s = weight s) :
    term h P M m (g*x.val) = weightedTerm h P M g m x weight := by
  unfold term weightedTerm
  split
  · rename_i p
    let s : S g := ⟨_,power_mem h P g x (-m) p⟩
    have u : g*x.val*s.val.val=s.val.val*(g*x.val) := (Commute.self_zpow _ (-m)).eq
    rw [inverseCharacter_eq M g x s u,he s u]
    simp only [s, Units.val_mul, Units.val_inv_eq_inv_val,mul_assoc]
  · rfl

/-- A statement about the categorical indicator in every positive degree. -/
def Formula (weight : (g : G) → P.H → S g → ℂˣ) : Prop :=
  ∃ q : PivotalStructure (D), q.IsSpherical ∧ ∀ (M : D) [Simple M] (g : G), HasDegree M g →
    ∀ l : ℕ, LinearMap.trace ℂ _ (cyclicRotationLinear ℂ q (Mᘁ : D) l) =
      (∑ x : P.H, weightedTerm h P M g (↑(l+1 : ℕ)) x (weight g x)) /
        Fintype.card (S g)

include n

/-- Direct formula with no auxiliary cochain. -/
theorem formula_of_weight (weight : (g : G) → P.H → S g → ℂˣ)
    (he : ∀ g (x : P.H) (s : S g), g*x.val*s.val.val=s.val.val*(g*x.val) →
      correction (P := P) g x s = weight g x s) : Formula h P weight := by
  obtain ⟨q,hq,e⟩ := simple_indicator h n P
  refine ⟨q,hq,fun M _ g hg l => ?_⟩
  rw [e M g hg]
  exact congrArg (· / (Fintype.card (S g) : ℂ)) (Finset.sum_congr rfl
    fun x _ => term_weight h P M g _ x _ (he g x))

theorem direct : Formula h P (correction (P := P)) :=
  formula_of_weight h n P _ fun _ _ _ _ => rfl

/-- Schauenburg, Theorem 4.2. -/
theorem adapted (adapt : ∀ (a b : G) (y : P.H), ω a b y = 1)
    (triv : ∀ a b, P.ψ a b = 1) : Formula h P (fun _ _ _ => 1) :=
  formula_of_weight h n P _ fun g x s _ => correction_adapted g x s adapt triv

/-- Schauenburg, Theorem 5.1, including the cochains of (5.6). -/
theorem gauged (η : G → G → ℂˣ) (δ : P.H → ℂˣ)
    (adapt : ∀ (a b : G) (y : P.H), ω a b y = associatorCoboundary η a b y)
    (triv : ∀ a b, P.ψ a b * η a b * (δ a * δ b / δ (a*b)) = 1) :
    Formula h P fun g x s =>
      η (g*x.val) s.val / η s.val (g*x.val) * η (s.val.val*g) (back g s) *
        η s.val g * δ s.val * δ (back g s) :=
  formula_of_weight h n P _ fun g x s p => correction_gauge g x s p η δ adapt triv

/-- Corollary 5.3 as amended by the 2016 erratum. -/
theorem trivial_cochain (triv : ∀ a b, P.ψ a b = 1) :
    Formula h P fun g x s =>
      (doubleTheta ω s.val g x * ω g (rightConjugation g s.val.val) (back g s))⁻¹ :=
  formula_of_weight h n P _ fun g x s p => correction_trivial g x s n p triv

end CatLib.GroupIndicator
