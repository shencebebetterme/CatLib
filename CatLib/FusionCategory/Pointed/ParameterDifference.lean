/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 01:52:13 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.ParameterOrbits

/-! # Differences of fixed subgroup parameters

Choose one fixed parameter on each subgroup that has one. Division by
its cochain cancels the associator and the conjugation correction.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec.SubgroupDatum
open CategoryTheory GradedVec.SubgroupAlgebra SemisimpleModuleModel
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
universe u
variable {k G : Type u} [Field k] [Group G] [Finite G] {ω : G → G → G → kˣ}
  {h : IsAssociatorCocycle ω} (P Q : SubgroupDatum h)
local notation "T" => TwistedGradedVec ω h

/-- The trivial associator with coefficients in k. -/
theorem trivialTwist (k G : Type u) [Field k] [Group G] :
    IsAssociatorCocycle (fun _ _ _ : G => (1 : kˣ)) := by
  intro a b c d
  simp

local notation "h₀" => trivialTwist k G

omit [Finite G] in
theorem coeff_law {a b c : G} (ha : a ∈ P.H) (hb : b ∈ P.H) (hc : c ∈ P.H) :
    P.coeff a b * P.coeff (a*b) c = ω a b c * (P.coeff b c * P.coeff a (b*c)) := by
  rw [coeff_mem _ ha hb,coeff_mem _ (P.H.mul_mem ha hb) hc,coeff_mem _ hb hc,
    coeff_mem _ ha (P.H.mul_mem hb hc)]
  exact P.law ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩

def difference (e : P.H = Q.H) : SubgroupDatum (trivialTwist k G) where
  H := P.H
  ψ a b := P.coeff a b / Q.coeff a b
  law := by
    intro a b c
    rw [one_mul,div_mul_div_comm,div_mul_div_comm]
    change P.coeff a b * P.coeff (a.val*b.val) c / (Q.coeff a b * Q.coeff (a.val*b.val) c) = _
    rw [coeff_law P a.property b.property c.property,
      coeff_law Q (e ▸ a.property : a.val ∈ Q.H) (e ▸ b.property) (e ▸ c.property),
      mul_div_mul_left_eq_div]
    rfl

omit [Finite G] in
theorem difference_coeff (e : P.H = Q.H) {a b : G} (ha : a ∈ P.H) (hb : b ∈ P.H) :
    (P.difference Q e).coeff a b = P.coeff a b / Q.coeff a b :=
  (P.difference Q e).coeff_mem ha hb

theorem difference_cancel (R : SubgroupDatum h) (e : P.H = R.H) (f : Q.H = R.H)
    (eq : (P.difference R e).base = (Q.difference R f).base) : P.base = Q.base := by
  rw [base_eq_iff,iso_iff_coeff] at eq ⊢
  obtain ⟨d,s,w⟩ := eq
  refine ⟨d,s,fun a ha b hb => ?_⟩
  have r := w a ha b hb
  rw [difference_coeff P R e ha hb,difference_coeff Q R f (d ▸ ha) (d ▸ hb),
    div_mul_eq_mul_div,← mul_div_assoc,div_left_inj] at r
  exact r

theorem difference_fixed {x : G} (e : P.H = Q.H) (p : x • P.base = P.base)
    (q : x • Q.base = Q.base) :
    x • (P.difference Q e).base = (P.difference Q e).base := by
  rw [smul_base,eq_comm,base_eq_iff,iso_iff_coeff] at p q ⊢
  obtain ⟨d,s,hs⟩ := p
  obtain ⟨f,t,ht⟩ := q
  have dr : (P.difference Q e).H = ((P.difference Q e).translated x).H := d
  refine ⟨dr,fun a => s a / t a,fun a ha b hb => ?_⟩
  have u := hs a ha b hb
  have v := ht a (e ▸ ha) b (e ▸ hb)
  have a' : rightConjugation x a ∈ P.H := (show a ∈ (P.translated x).H from d ▸ ha)
  have b' : rightConjugation x b ∈ P.H := (show b ∈ (P.translated x).H from d ▸ hb)
  rw [coeff_translate P x (d ▸ ha) (d ▸ hb)] at u
  rw [coeff_translate Q x (f ▸ e ▸ ha) (f ▸ e ▸ hb)] at v
  dsimp only
  rw [difference_coeff P Q e ha hb,coeff_translate _ _ (dr ▸ ha) (dr ▸ hb),
    difference_coeff P Q e a' b',div_mul_div_comm,u,v,div_mul_div_comm,← div_mul_div_comm,
    mul_div_mul_left_eq_div]
  simp [conjugationCochain]

end CatLib.TwistedGradedVec.SubgroupDatum
