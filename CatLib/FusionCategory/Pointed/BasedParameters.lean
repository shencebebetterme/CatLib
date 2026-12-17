/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 01:50:10 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.ConjugateAlgebra

/-! # Subgroup parameters before taking orbits

Retaining the basepoint of a transitive module category means identifying
cochains up to a change of basis, without conjugating the subgroup.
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

/-- An arbitrary extension by one, used only on supporting degrees. -/
def coeff (a b : G) : kˣ :=
  if e : a ∈ P.H ∧ b ∈ P.H then P.ψ ⟨a,e.1⟩ ⟨b,e.2⟩ else 1

omit [Finite G] in
theorem coeff_mem {a b : G} (ha : a ∈ P.H) (hb : b ∈ P.H) :
    P.coeff a b = P.ψ ⟨a,ha⟩ ⟨b,hb⟩ := dite_eq_left ⟨ha,hb⟩

omit [Finite G] in
theorem coeff_translate (x : G) {a b : G} (ha : a ∈ (P.translated x).H)
    (hb : b ∈ (P.translated x).H) :
    (P.translated x).coeff a b =
      conjugationCochain ω x a b * P.coeff (rightConjugation x a) (rightConjugation x b) := by
  rw [coeff_mem _ ha hb,coeff_mem _ (show rightConjugation x a ∈ P.H from ha)
    (show rightConjugation x b ∈ P.H from hb)]
  rfl

theorem iso_iff_coeff :
    Nonempty (P.alg ≅ Q.alg) ↔ P.H = Q.H ∧
      ∃ s : G → kˣ, ∀ a ∈ P.H, ∀ b ∈ P.H,
        P.coeff a b * s (a*b) = s a * s b * Q.coeff a b := by
  by_cases eq : P.H = Q.H
  · rw [and_iff_right eq]
    obtain ⟨H,ψ,hψ⟩ := P
    obtain ⟨L,φ,hφ⟩ := Q
    change H = L at eq
    subst L
    rw [iso_iff_rescaling H _ h ψ φ hψ hφ]
    constructor
    · rintro ⟨s,w⟩
      refine ⟨fun a => if e : a ∈ H then s ⟨a,e⟩ else 1,?_⟩
      intro a ha b hb
      change a ∈ H at ha
      change b ∈ H at hb
      dsimp only
      rw [coeff_mem _ ha hb,coeff_mem _ ha hb,dite_eq_left ha,dite_eq_left hb,
        dite_eq_left (H.mul_mem ha hb)]
      exact w ⟨a,ha⟩ ⟨b,hb⟩
    · rintro ⟨s,w⟩
      refine ⟨fun a => s a,fun a b => ?_⟩
      have e := w a a.property b b.property
      rw [coeff_mem _ a.property b.property,coeff_mem _ a.property b.property] at e
      exact e
  · exact iff_of_false (fun i => eq (subgroup_of_iso i.some)) (fun e => eq e.1)

def basedSetoid (h : IsAssociatorCocycle ω) : Setoid (SubgroupDatum h) where
  r P Q := Nonempty (P.alg ≅ Q.alg)
  iseqv := ⟨fun _ => ⟨Iso.refl _⟩,fun e => ⟨e.some.symm⟩,fun i j => ⟨i.some ≪≫ j.some⟩⟩

abbrev Based (h : IsAssociatorCocycle ω) := Quotient (basedSetoid h)
def base : Based h := Quotient.mk _ P

theorem base_eq_iff : P.base = Q.base ↔ Nonempty (P.alg ≅ Q.alg) := Quotient.eq

theorem translate_iso (x : G) (w : Nonempty (P.alg ≅ Q.alg)) :
    Nonempty ((P.translated x).alg ≅ (Q.translated x).alg) := by
  obtain ⟨eq,s,hs⟩ := (P.iso_iff_coeff Q).mp w
  have e : (P.translated x).H = (Q.translated x).H := by rw [translated_group,translated_group,eq]
  refine (iso_iff_coeff _ _).mpr ⟨e,fun a => s (rightConjugation x a),fun a ha b hb => ?_⟩
  dsimp only
  rw [coeff_translate _ _ ha hb,coeff_translate _ _ (e ▸ ha) (e ▸ hb),map_mul,
    mul_assoc,hs (rightConjugation x a) ha (rightConjugation x b) hb]
  ac_rfl

theorem translate_mul (x y : G) :
    (P.translated (x*y)).base = ((P.translated y).translated x).base := by
  have c (a : G) : rightConjugation y (rightConjugation x a) = rightConjugation (x*y) a := by
    simp [rightConjugation,mul_assoc]
  have e : (P.translated (x*y)).H = ((P.translated y).translated x).H := by
    ext a
    change rightConjugation (x*y) a ∈ P.H ↔ rightConjugation y (rightConjugation x a) ∈ P.H
    rw [c]
  rw [base_eq_iff,iso_iff_coeff]
  refine ⟨e,fun a => doubleTheta ω a x y,fun a ha b hb => ?_⟩
  have p : rightConjugation x a ∈ (P.translated y).H := show a ∈ ((P.translated y).translated x).H from e ▸ ha
  have q : rightConjugation x b ∈ (P.translated y).H := show b ∈ ((P.translated y).translated x).H from e ▸ hb
  rw [coeff_translate _ _ ha hb,coeff_translate _ _ (e ▸ ha) (e ▸ hb),coeff_translate _ _ p q,c,c]
  have z := doubleTheta_conjugationCochain h a b x y
  apply Additive.ofMul.injective
  replace z := congrArg Additive.ofMul z
  simp only [ofMul_mul] at z ⊢
  linear_combination (norm := abel) -z

end CatLib.TwistedGradedVec.SubgroupDatum
