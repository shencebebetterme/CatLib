/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:38:59 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Sphericalization.SignSector
public import CatLib.FusionCategory.Sphericalization.Rules
public import CatLib.FusionCategory.Center.InducedUnit
public import CatLib.FusionCategory.Indicators.EvenInductionTrace

/-! # Even induction traces and forced mass for the negative unit -/

@[expose] public section
open CatLib.FusionCenter
noncomputable section
namespace CatLib.SelfDualSphericalization
open CategoryTheory CategoryTheory.MonoidalCategory CatLib
open SelfDualSphericalization
open CatLib.SphericalCover (uniform uniform_component signScalar signedRepIso)
open scoped Classical
set_option backward.isDefEq.respectTransparency false
open scoped CatLib.SelfDualSphericalization.Cover
attribute [local instance] centerRigid
variable {C : Type*} [Category* C] [FusionCategory ℂ C] (sd : SelfDualSimples C)

/-- Negating both double-dual lifts preserves each isomorphism between them. -/
def oppositeIso {X Y : Cover sd} (g : X ≅ Y) : opposite sd X ≅ opposite sd Y :=
  SphericalCover.isoMk ((SphericalCover.forget _).mapIso g) (by
    change g.hom.1 ≫ ((-1 : ℂ) • Y.lift.1.hom) = ((-1 : ℂ) • X.lift.1.hom) ≫ (doubleDual C).map g.hom.1
    rw [Linear.comp_smul, Linear.smul_comp, g.hom.2])

/-- The negatively labelled unit is represented by the central sign downstairs. -/
def negativeUnitRepIso : ((simpleClasses sd) (true, fusionUnitClass ℂ)).rep ≅ signObject sd := by
  let u := fusionUnitClass (C := C) ℂ
  let t := comparison sd
  let v : uniform t true u.rep ≅ opposite sd (positive sd u) := SphericalCover.isoMk (Iso.refl _) (by
    simp only [Iso.refl_hom, Category.id_comp, uniform_component]
    simp [opposite, positive, lift, NormalizedLift.opposite_hom, signScalar, t])
  exact signedRepIso t true u ≪≫ v ≪≫ oppositeIso sd (positiveUnitIso sd)

variable [Fintype (SimpleClass (Cover sd))] [IsFusionCategory ℂ (Center (Cover sd))]
  [Fintype (SimpleClass (Center (Cover sd)))]

/-- On induction of the negative unit, every even twist power has trace
minus the corresponding trace on the induced unit. -/
theorem normalizedInductionTrace_sign (n : ℕ) :
    normalizedInductionTrace (coverPivotal sd) (coverPivotal_spherical sd) n
      ((simpleClasses sd) (true, fusionUnitClass ℂ)) = -1 := by
  let E := Cover sd
  let p := coverPivotal sd
  let r := FusionCenter.ribbonCenterOfSpherical ℂ p (coverPivotal_spherical sd)
  let I := (inductionAdjunction (C := E) ℂ).1
  let U := fusionUnitClass (C := E) ℂ
  let M := (simpleClasses sd) (true, fusionUnitClass ℂ)
  let q := tensorSimplePerm (centralSign sd) (centralSign_square sd)
  let z (b : SimpleClass (Center E)) := ribbonTrace ℂ r b.rep (𝟙 b.rep)
  let θ := twistScalar ℂ r
  let v (b : SimpleClass (Center E)) (X : E) := Module.finrank ℂ (b.rep ⟶ I.obj X)
  have multi (b) : v (q b) M.rep = v b U.rep :=
    ((Linear.homCongr ℂ (Iso.refl _) (I.mapIso (negativeUnitRepIso sd))).finrank_eq.trans
      (centralSignPerm_multiplicity sd b)).trans
        (Linear.homCongr ℂ (Iso.refl _) (I.mapIso (fusionUnitClassRepIso (C := E) ℂ).symm)).finrank_eq
  have pairDim (b) : z (q b) = -z b := by
    dsimp only [z]
    simp_rw [centerDimension_eq_pivotalDimension p r (centerBraidingTwist_induced p)]
    exact centralSignPerm_dimension sd b
  have pairTwist (b) : θ (q b)^(2*n) = θ b^(2*n) := by
    rw [pow_mul, centralSignPerm_twist sd r b, ← pow_mul]
  have eq : inductionTwistTrace r M (2*n) = -inductionTwistTrace r U (2*n) := by
    simp only [inductionTwistTrace, ribbonTrace_twist_pow]
    change (∑ b, (v b M.rep : ℂ) * θ b ^ (2*n) * z b) = - ∑ b, (v b U.rep : ℂ) * θ b ^ (2*n) * z b
    rw [← Equiv.sum_comp q (fun b => (v b M.rep : ℂ) * θ b ^ (2*n) * z b), ← Finset.sum_neg_distrib]
    simp only [multi, pairTwist, pairDim, mul_neg]
  have one := normalizedInductionTrace_unit p (coverPivotal_spherical sd) n
  change inductionTwistTrace r U (2*n) / _ = 1 at one
  change inductionTwistTrace r M (2*n) / _ = -1
  rw [eq, neg_div, one]

/-- The sign translates of positive-dimension constituents of the induced unit
are disjoint from it. Their union doubles its mass at squared twist one. -/
theorem sign_forced_sector
    (pos : ∀ b ∈ (inducedUnitSupport (C := Cover sd)), 0 < (pivotalDimension ℂ (coverPivotal sd) b.rep.1).re) :
    let p := coverPivotal sd
    let h := coverPivotal_spherical sd
    let s := inducedUnitSupport (C := Cover sd)
    ∃ T : Finset (SimpleClass (Center (Cover sd))),
      T.card = 2*s.card ∧ (∀ b ∈ T, centerTwistSquare p h b = 1) ∧
      ∑ b ∈ T, centerWeight p b = 2*∑ b ∈ s, centerWeight p b := by
  intro p h s
  let q := tensorSimplePerm (centralSign sd) (centralSign_square sd)
  let t := s.map q.toEmbedding
  have dis : Disjoint s t := by
    apply Finset.disjoint_left.mpr
    intro x hx ht
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ht
    have a := pos b hb
    have a' := pos _ hx
    change 0 < (pivotalDimension ℂ p (q b).rep.1).re at a'
    rw [centralSignPerm_dimension sd b, Complex.neg_re] at a'
    linarith
  let r := FusionCenter.ribbonCenterOfSpherical ℂ p h
  have twist (b) (hb : b ∈ s) : centerTwistSquare p h b = 1 := by
    have ht := inducedUnitSupport_twist p r (centerBraidingTwist_induced p) b hb
    change twistScalar ℂ r b^2 = 1
    simp [ht]
  refine ⟨s ∪ t, by rw [Finset.card_union_of_disjoint dis, Finset.card_map, two_mul], ?_, ?_⟩
  · intro b hb
    rcases Finset.mem_union.mp hb with v | w
    · exact twist b v
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp w
      exact (centralSignPerm_twist sd r i).trans (twist i hi)
  · have w (b) : centerWeight p (q b) = centerWeight p b := by
      unfold centerWeight
      rw [centralSignPerm_dimension sd b, neg_div, neg_sq]
    rw [Finset.sum_union dis, Finset.sum_map, two_mul]
    simp only [Function.Embedding.coeFn_mk, w]

end CatLib.SelfDualSphericalization
