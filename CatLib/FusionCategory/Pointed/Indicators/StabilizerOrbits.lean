/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 20:23:32 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Indicators.StabilizerSum

/-! # Stabilizer orbits and centralizer denominators -/

@[expose] public section
noncomputable section
namespace CatLib.GroupIndicator
open CategoryTheory MonoidalCategory Limits GradedVec TwistedGradedVec FusionCenter
open scoped Classical
attribute [local instance] centerRigid fusionCategory_center Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

open GroupTheoreticalCategory MulAction

theorem sum_by_orbit (K X : Type*) [Group K] [Fintype K] [Fintype X] [DecidableEq X] [MulAction K X]
    (f : X → ℂ) (inv : ∀ (a : K) (x : X), f (a • x) = f x) :
    letI := Fintype.ofFinite (orbitRel.Quotient K X)
    (∑ x, f x) / Fintype.card K = ∑ i : orbitRel.Quotient K X,
      f i.out / Fintype.card (stabilizer K i.out) := by
  let := Fintype.ofFinite (orbitRel.Quotient K X)
  rw [← (selfEquivSigmaOrbits K X).symm.sum_comp,Fintype.sum_sigma,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e (b : orbit K i.out) : f ((selfEquivSigmaOrbits K X).symm ⟨i,b⟩) = f i.out := by
    change f b.val = _
    obtain ⟨a,p⟩ := b.property
    exact (congrArg f p.symm).trans (inv _ _)
  simp_rw [e,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [div_eq_div_iff (by exact_mod_cast Fintype.card_ne_zero)
    (by exact_mod_cast Fintype.card_ne_zero),mul_comm _ (f _),mul_assoc,
    ← Nat.cast_mul,card_orbit_mul_card_stabilizer_eq_card_group]

section
variable {G : Type*} [Group G] (H : Subgroup G) (g : G)

/-- Conjugation on gH, written in the coordinates x ↦ gx. -/
@[instance_reducible] def cosetAction : MulAction (stabilizerAt H g) H where
  smul s x := back g s⁻¹ * x * s.val⁻¹
  one_smul x := by
    change back g (1 : stabilizerAt H g)⁻¹ * x * (1 : H)⁻¹ = x
    apply Subtype.ext
    simp [back]
  mul_smul s t x := by
    change back g (s*t)⁻¹ * x * (s.val*t.val)⁻¹ =
      back g s⁻¹ * (back g t⁻¹ * x * t.val⁻¹) * s.val⁻¹
    rw [mul_inv_rev,back_mul,mul_inv_rev]
    simp [mul_assoc]

attribute [local instance] cosetAction

theorem coset_smul (s : stabilizerAt H g) (x : H) :
    g*(s • x : H).val = rightConjugation s.val.val⁻¹ (g*x.val) := by
  change g*(back g s⁻¹ * x * s.val⁻¹).val = _
  simp [back,rightConjugation,mul_assoc]

theorem stabilizer_iff (x : H) (s : stabilizerAt H g) :
    s ∈ stabilizer (stabilizerAt H g) x ↔ s.val.val*(g*x.val)=(g*x.val)*s.val.val := by
  rw [mem_stabilizer_iff,← Subtype.val_inj,← mul_right_inj g,coset_smul]
  simp [rightConjugation, mul_inv_eq_iff_eq_mul]

end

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

attribute [local instance] cosetAction
local notation "S" => stabilizerAt P.H

include n in
/-- The orbit alternative (5.5). By stabilizer_iff the denominator is
the cardinality of S ∩ C_G(gx). -/
theorem orbit_formula (weight : (g : G) → P.H → S g → ℂˣ)
    (he : ∀ g (x : P.H) (s : S g), g*x.val*s.val.val=s.val.val*(g*x.val) →
      correction (P := P) g x s = weight g x s) :
    ∃ q : PivotalStructure (D), q.IsSpherical ∧ ∀ (M : D) [Simple M] (g : G), HasDegree M g →
    ∀ l : ℕ, letI := Fintype.ofFinite (orbitRel.Quotient (S g) P.H)
    LinearMap.trace ℂ _ (cyclicRotationLinear ℂ q (Mᘁ : D) l) =
      ∑ i : orbitRel.Quotient (S g) P.H, weightedTerm h P M g (↑(l+1 : ℕ)) i.out (weight g i.out) /
        Fintype.card (stabilizer (S g) i.out) := by
  obtain ⟨q,hq,e⟩ := formula_of_weight h n P weight he
  refine ⟨q,hq, fun M _ g hg l => (e M g hg l).trans ?_⟩
  refine sum_by_orbit (S g) P.H (fun x => weightedTerm h P M g (↑(l+1 : ℕ)) x (weight g x)) fun a x => ?_
  rw [← term_weight h P _ _ _ _ _ (he g _),← term_weight h P _ _ _ _ _ (he g _),coset_smul]
  exact term_invariant h n P M _ _ a.val⁻¹

end CatLib.GroupIndicator
