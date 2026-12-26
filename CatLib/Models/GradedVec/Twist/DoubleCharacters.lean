/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 14:19:39 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.DoubleSMatrix

/-! # The twisted-double character and S-matrix in centralizer coordinates

The choice of conjugators s_a identifies the flux a with the space of π.
For a commuting pair (a,b), the conjugate s_a b s_a⁻¹ belongs to C_G(g).
Its projective character is multiplied by the change-of-section factor.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory GradedVec TwistedGradedVec FusionCenter
open scoped Classical
universe u
variable {G k : Type u} [Group G] [Field k] {ω : G → G → G → kˣ}
  {h : IsAssociatorCocycle ω}

/-- Intertwined endomorphisms, e f = g e, have equal ordinary traces. -/
theorem trace_of_intertwiner {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (e : V ≃ₗ[K] W) (f : Module.End K V) (g : Module.End K W)
    (comm : ∀ v, e (f v) = g (e v)) : LinearMap.trace K _ f = LinearMap.trace K _ g := by
  have eq : e.conj f = g := LinearMap.ext fun w => by
    change e (f (e.symm w)) = g w
    rw [comm,e.apply_symm_apply]
  rw [← eq,LinearMap.trace_conj']

/-- Central isomorphisms preserve all values χ(a,b) of the flux character. -/
theorem TwistedGradedVec.fluxCharacter_iso {X Y : Center (TwistedGradedVec ω h)}
    (i : X ≅ Y) (a b : G) : fluxCharacter X a b = fluxCharacter Y a b := by
  unfold fluxCharacter
  split
  · rename_i p
    let e := ((GradedVec.eval k a).mapIso
      ((Center.forget (TwistedGradedVec ω h)).mapIso i)).toLinearEquiv
    exact trace_of_intertwiner e _ _ (map_centralTransport i.hom b p)
  · rfl

namespace ConjugacySection
variable {g : G} (s : ConjugacySection g) {V : Type u} [AddCommGroup V] [Module k V]
    (π : ProjectiveRightAction (centralizerMultiplier ω g) V)

/-- The induced character is zero unless a ∈ [g] and ab = ba. On this locus
it equals θ_g(s_a,b)/θ_g(s_a b s_a⁻¹,s_a) times tr π(s_a b s_a⁻¹). -/
def inducedCharacter (a b : G) : k :=
  if p : a*b=b*a then
    if ha : IsConj g a then
      (s.weight ω ha p : k) * LinearMap.trace k V (π.act (s.residue ha p)).toLinearMap
    else 0
  else 0

variable [Fintype G] [FiniteDimensional k V] (h : IsAssociatorCocycle ω)

/-- The character of the induced central object is the explicit projective character sum. -/
theorem fluxCharacter_inducedCenter (a b : G) :
    fluxCharacter (s.inducedCenter π h) a b = s.inducedCharacter π a b := by
  unfold fluxCharacter inducedCharacter
  split
  · rename_i p
    have e : (centralTransport (s.inducedCenter π h) b p).toLinearMap =
        (s.transport π b p).toLinearMap := LinearMap.ext fun v =>
      centralTransport_centerObject (X := (s.inducedCenter π h).1) (s.induce π h) b p v
    refine (congrArg (LinearMap.trace k _) e).trans ?_
    split
    · rename_i ha
      let f := (s.weight ω ha p : k) • (π.act (s.residue ha p)).toLinearMap
      refine (trace_of_intertwiner (eval k V ha) _ f (s.transport_apply π ha ha p)).trans ?_
      exact map_smul (LinearMap.trace k V) _ _
    · rename_i ha
      have : IsEmpty (PLift (IsConj g a)) := ⟨fun i => ha i.down⟩
      rw [Subsingleton.elim (s.transport π b p).toLinearMap 0]
      exact map_zero (LinearMap.trace k (PLift (IsConj g a) → V))
  · rfl

end ConjugacySection

namespace TwistedDouble
variable [Fintype G] (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)

/-- Label the simple objects of Z(Vec_G^ω) by the same pairs as the double. -/
def centerClassification : SimpleLabel ω ≃ SimpleClass (Center (TwistedGradedVec ω h)) :=
  (simpleClassification h n).trans
    (SimpleClass.equivOfEquivalence (braidedCenterEquivalence h n).symm)

/-- In the coordinates ([g],[π]), use the projective character formula on C_G(g). -/
def labelCharacter (z : SimpleLabel ω) : G → G → k :=
  (ConjugacySection.choose (classRep z.1)).inducedCharacter z.2.out.action

/-- The representative of the central simple labelled by z is isomorphic to
the explicit object induced from the chosen representative π of z. -/
def centerLabelIso (z : SimpleLabel ω) :
    (centerClassification h n z).rep ≅
      (ConjugacySection.choose (classRep z.1)).inducedCenter z.2.out.action h := by
  let F := (braidedCenterEquivalence h n).inverse
  let P := z.2.out
  have eq : simpleClassification h n z = SimpleClass.of (simpleModule h n P) :=
    congrArg (inductionEmbedding h n (classRep z.1)) (Quotient.out_eq z.2).symm
  refine SimpleClass.mapRepIso F (simpleClassification h n z) ≪≫ F.mapIso ?_ ≪≫
    recoveryIso n ((ConjugacySection.choose (classRep z.1)).inducedCenter P.action h)
  rw [eq]
  exact SimpleClass.repOfIso (simpleModule h n P)

/-- Character evaluation on the categorical simple indexed by ([g],[π]). -/
theorem fluxCharacter_label (z : SimpleLabel ω) (a b : G) :
    fluxCharacter (centerClassification h n z).rep a b = labelCharacter z a b :=
  (fluxCharacter_iso (centerLabelIso h n z) a b).trans
    ((ConjugacySection.choose (classRep z.1)).fluxCharacter_inducedCenter z.2.out.action h a b)

section Complex
attribute [local instance] centerRigid fusionCategory_center
variable {G : Type} [Group G] [Fintype G] {ω : G → G → G → ℂˣ}
  (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)

/-- The normalized S-entry computed from the two projective characters. -/
def labelS (i j : SimpleLabel ω) : ℂ :=
  (∑ a : G, ∑ b : G, labelCharacter i a b * labelCharacter j b a) / Fintype.card G

/-- Relate the entry of the unnormalized categorical S-matrix directly to
the character formula, independently of an enumeration of the simple classes. -/
theorem sMatrix_div_card_label (i j : SimpleLabel ω) :
    (centerRibbon h).sMatrix ℂ (centerClassification h n i) (centerClassification h n j) /
      Fintype.card G = labelS i j := by
  simp only [sMatrix_eq_sum, fluxCharacter_label, labelS]

/-- Projective characters compute the normalized categorical S-matrix in the
basis of simples indexed by conjugacy classes and centralizer irreducibles. -/
theorem normalizedS_label [Fintype (SimpleClass (TwistedGradedVec ω h))]
    (i j : SimpleLabel ω) :
    centerNormalizedS (normalizedPivot h) (centerRibbon h)
      (centerClassification h n i) (centerClassification h n j) = labelS i j := by
  simp only [centerNormalizedS, Matrix.of_apply, normalizedPivot_sum_sq, sMatrix_div_card_label]

end Complex
end TwistedDouble
end CatLib
