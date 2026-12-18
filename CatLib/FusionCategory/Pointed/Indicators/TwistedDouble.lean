/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 19:58:58 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Indicators.DoubleConjugation

/-! # Schauenburg's corrected indicator formula for twisted doubles -/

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

open TwistedDouble
local notation "γ" => conjugationCochain ω
set_option quotPrecheck false in
local notation "P" => (centerRibbon h).toBraidingTwist.toPivotal
set_option maxHeartbeats 700000

variable {g : G} (π : ProjectiveIrrep (centralizerMultiplier ω g))

/-- The projective left action is the inverse of the right transport. -/
def leftCharacter (s : G) : ℂ :=
  if p : g*s=s*g then LinearMap.trace ℂ π.space
    (π.action.act ⟨s,Subgroup.mem_centralizer_singleton_iff.mpr p.symm⟩).symm.toLinearMap else 0

variable (a : SimpleClass (Center (TwistedGradedVec ω h))) (sectionG : ConjugacySection g)
    (e : a.rep ≅ sectionG.inducedCenter π.action h)

include n e in
theorem base_character (s : G) :
    inverseFluxCharacter a.rep g s = leftCharacter π s := by
  have eq : inverseFluxCharacter a.rep g s =
      inverseFluxCharacter (sectionG.inducedCenter π.action h) g s := by
    rw [inverse_character h n, inverse_character h n,fluxCharacter_iso e]
  rw [eq,inverseFluxCharacter,leftCharacter]
  split
  · rename_i p
    let b : Subgroup.centralizer ({g} : Set G) :=
      ⟨s,Subgroup.mem_centralizer_singleton_iff.mpr p.symm⟩
    let X := sectionG.inducedCenter π.action h
    let u := ConjugacySection.eval ℂ π.space (IsConj.refl g)
    have he (v : X.1.obj.obj ⟨g⟩) : u (centralTransport X s p v) = π.action.act b (u v) := by
      refine (congrArg u (centralTransport_centerObject (X := X.1)
        (sectionG.induce π.action h) s p v)).trans ?_
      exact sectionG.transport_base π.action n b v
    apply trace_of_intertwiner u
    intro v
    apply (π.action.act b).injective
    change π.action.act b (u ((centralTransport X s p).symm v)) =
      π.action.act b ((π.action.act b).symm (u v))
    rw [← he,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  · rfl

include n e in
theorem off_class (m : ℤ) (b : G) (ne : ¬ IsConj g b) :
    ∑ x : G, doubleTerm h a.rep m b x = 0 := by
  refine Finset.sum_eq_zero fun x _ => ?_
  unfold doubleTerm
  split
  · rw [inverse_character h n,fluxCharacter_iso e,sectionG.fluxCharacter_inducedCenter]
    unfold ConjugacySection.inducedCharacter
    split <;> rw [mul_zero,mul_zero]
  · rfl

/-- The coefficient contains the inverse tensor correction in CatLib's
right-action convention. Equivalently, use Schauenburg's α for ω⁻¹. -/
def doubleValue (m : ℤ) : ℂ :=
  (∑ x : G, if (g*x)^m = x^m then
    ((factor ω x m / factor ω (g*x) m : ℂˣ) : ℂ) * (γ (x^m) g x : ℂ)⁻¹ *
      leftCharacter π (x^m) else 0) / Nat.card (Subgroup.centralizer ({g} : Set G))

include n e in
theorem double_indicator (l : ℕ) :
    LinearMap.trace ℂ _ (cyclicRotationLinear ℂ (P) (a.repᘁ : Z) l) =
      doubleValue π (↑(l+1 : ℕ)) := by
  let : Finite (SimpleClass (Z)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Z))
  rw [double_sum h n, orbit_sum g _ (fun _ hg => flux_conjugate h n _ _ hg)
    (off_class h n π a sectionG e _)]
  simp only [doubleTerm,doubleValue,base_character h n π a sectionG e]

/-- Theorem 6.1 with the published correction, for every simple label. -/
theorem double_label (z : SimpleLabel ω) (l : ℕ) :
    LinearMap.trace ℂ _ (cyclicRotationLinear ℂ (P)
      ((centerClassification h n z).repᘁ : Z) l) = doubleValue z.2.out (↑(l+1 : ℕ)) :=
  double_indicator h n _ _ _ (centerLabelIso h n z) l

end CatLib.GroupIndicator
