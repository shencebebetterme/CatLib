/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 20:17:46 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Indicators.DoubleConjugation
public import CatLib.FusionCategory.Pointed.Indicators.CosetAverage
public import CatLib.FusionCategory.Pointed.Indicators.SubgroupSum

/-! # Collection of homogeneous contributions on a double coset -/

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

open SubgroupMaps GroupTheoreticalCategory
local notation "c" => rightConjugation

theorem inverseCharacter_conjugate (M : D) {g : G} {s : P.H}
    (p : g*s.val=s.val*g) (y : P.H) :
    inverseCharacter (P := P) M (c y.val g) (c y s) =
      ((ratio ω g s y : ℂˣ) : ℂ) * inverseCharacter (P := P) M g s := by
  have eq : (c y s).val = c y.val s.val := by simp [rightConjugation]
  have q : c y.val g * (c y s).val = (c y s).val * c y.val g := by
    rw [eq,← map_mul,p,map_mul]
  have u : g*(s*y).val=(s*y).val*c y.val g := by
    rw [Subgroup.coe_mul,← mul_assoc,p,mul_assoc,slide g y,mul_assoc]
  rw [inverseCharacter,inverseCharacter,dite_eq_left p,dite_eq_left q,ratio,← eq]
  apply trace_inverse_transport (transport (P := P) M y (slide g y)) _ _
    (θ g s y) (θ g y (c y s)) (transport (P := P) M (s*y) u)
  · exact fun v => transport_comp M s y _ _ v u
  · intro v
    have e : g*(y*c y s).val=(y*c y s).val*c y.val g := by rw [← slide]; exact u
    rw [transport_comp M y (c y s) _ _ v e]
    simp only [← slide s y]

include n in
theorem term_invariant (M : D) (m : ℤ) (g : G) (y : P.H) :
    term h P M m (c y.val g) = term h P M m g := by
  have eq : c y.val g ^ (-m) ∈ P.H ↔ g ^ (-m) ∈ P.H := by
    rw [← map_zpow]
    simp only [rightConjugation, MulAut.conj_apply, inv_inv]
    rw [P.H.mul_mem_cancel_right y.property,P.H.mul_mem_cancel_left (P.H.inv_mem y.property)]
  unfold term
  by_cases p : g ^ (-m) ∈ P.H
  · rw [dite_eq_left p, dite_eq_left (eq.mpr p)]
    let s : P.H := ⟨_,p⟩
    have e : (⟨_,eq.mpr p⟩ : P.H) = c y s := by
      apply Subtype.ext
      change c y.val g ^ (-m) = _
      rw [← map_zpow]
      simp [rightConjugation,s]
    rw [e, inverseCharacter_conjugate h P M (s := s) (Commute.self_zpow g (-m)).eq,
      factor_conjugate h n,Units.val_mul]
    unfold s
    field_simp
  · rw [dite_eq_right p,dite_eq_right (mt eq.mp p)]

theorem term_support (M : D) (m : ℤ) (b : G) (u : term h P M m b ≠ 0) :
    HasDegree M b := by
  by_contra e
  have : Subsingleton (M.X.obj.obj ⟨b⟩) := not_nontrivial_iff_subsingleton.mp e
  apply u
  unfold term inverseCharacter
  split
  · split
    · have z (f : Module.End ℂ (M.X.obj.obj ⟨b⟩)) : LinearMap.trace ℂ _ f = 0 :=
        (congrArg (LinearMap.trace ℂ _) (Subsingleton.elim f 0)).trans (map_zero _)
      rw [z,mul_zero]
    · rw [mul_zero]
  · rfl

include n in
theorem simple_indicator :
    ∃ q : PivotalStructure (D), q.IsSpherical ∧ ∀ (M : D) [Simple M] (g : G), HasDegree M g →
      ∀ l : ℕ, LinearMap.trace ℂ _ (cyclicRotationLinear ℂ q (Mᘁ : D) l) =
        (∑ x : P.H, term h P M (↑(l+1 : ℕ)) (g*x.val)) / Fintype.card (stabilizerAt P.H g) := by
  obtain ⟨q,hq,e⟩ := subgroup_indicator h n P
  exact ⟨q,hq,fun M _ g hg l => (e M l).trans (coset_average P.H g _
    (term_invariant h n P M _) fun b u => hg.unique (term_support h P M _ b u))⟩

end CatLib.GroupIndicator
