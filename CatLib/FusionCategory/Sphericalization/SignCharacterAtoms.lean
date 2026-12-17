/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:13:24 +08:00
-/
module

public import CatLib.FusionCategory.Center.InducedPartialCharacters

public import CatLib.FusionCategory.Sphericalization.SignTranslateTwist
public import CatLib.FusionCategory.Center.InducedUnitCharacters
public import CatLib.FusionCategory.Center.TwistMeasure
public import CatLib.FusionCategory.Sphericalization.Rules

/-! # The ordinary and signed atoms of the central twist measure -/

@[expose] public section
noncomputable section
namespace CatLib.SelfDualSphericalization
open CategoryTheory CategoryTheory.MonoidalCategory CatLib FusionCenter CharacterProjector
set_option backward.isDefEq.respectTransparency false
attribute [local instance] monoidal abelian coverRigid coverMonoidalPreadditive coverFusion centerRigid

variable {C : Type*} [Category* C] [FusionCategory ℂ C] (sd : SelfDualSimples C)
    [Fintype (SimpleClass (Cover sd))] [IsFusionCategory ℂ (Center (Cover sd))]
    [Fintype (SimpleClass (Center (Cover sd)))]

/-- For any injective family of characters the constituents and their sign translates
are distinct. Both copies have weight `1/f²`. Their twists are respectively
one and the value of the character at the negative unit. -/
theorem partialCharacterTwistAtoms {ι : Type*}
    (χ : ι → GrothendieckRing (Cover sd) →+* ℂ)
    (injective : Function.Injective χ) :
    let p := coverPivotal sd
    let r := ribbonCenterOfSpherical ℂ p (coverPivotal_spherical sd)
    ∃ a : Bool × ι ↪ SimpleClass (Center (Cover sd)), ∀ t i,
      centerWeight p (a (t,i)) = (codegree (χ i))⁻¹ ^ 2 ∧
      twistScalar ℂ r (a (t,i)) = if t then χ i (GrothendieckRing.of (signObject sd)) else 1 := by
  classical
  intro p r
  let D := ∑ j : SimpleClass (Cover sd), pivotalDimension ℂ p j.rep ^ 2
  have nd : D ≠ 0 := sphericalGlobalDimension_ne_zero p (coverPivotal_spherical sd)
  have dual (i) (j : SimpleClass (Cover sd)) :=
    congrArg (χ i) (GrothendieckRing.of_iso (cover_selfDual sd j.rep).some.symm)
  have pos (i) := (InducedUnit.codegree_positive (χ i) (dual i)).1
  have nz (i) : codegree (χ i) ≠ 0 := fun h => by simpa [h] using pos i
  obtain ⟨b,hb⟩ := InducedUnit.constituents_with_transfer_of_selfDual_characters p
    (coverPivotal_spherical sd) (fun i => cover_selfDual sd i.rep) χ injective
  let q := tensorSimplePerm (centralSign sd) (centralSign_square sd)
  let a (w : Bool × ι) := if w.1 then q (b w.2).1 else (b w.2).1
  have origin (i) : pivotalDimension ℂ p (b i).1.rep.1 = D / codegree (χ i) := (hb i).1
  have apart (i j) : (b i).1 ≠ q (b j).1 := by
    intro eq
    have opposite := centralSignPerm_dimension sd (b j).1
    change pivotalDimension ℂ p (q (b j).1).rep.1 = -pivotalDimension ℂ p (b j).1.rep.1 at opposite
    rw [← eq, origin, origin] at opposite
    field_simp [nz] at opposite
    have re := congrArg Complex.re opposite
    simp only [Complex.neg_re] at re
    linarith only [pos i,pos j,re]
  have inj : Function.Injective a := by
    rintro ⟨t,i⟩ ⟨u,j⟩ eq
    cases t <;> cases u
    · exact Prod.ext rfl (b.injective (Subtype.ext eq))
    · exact False.elim (apart i j eq)
    · exact False.elim (apart j i eq.symm)
    · exact Prod.ext rfl (b.injective (Subtype.ext (q.injective eq)))
  refine ⟨⟨a,inj⟩,fun t i => ?_⟩
  have weight : centerWeight p (b i).1 = (codegree (χ i))⁻¹ ^ 2 := by
    change (pivotalDimension ℂ p (b i).1.rep.1 / D)^2 = _
    rw [origin]
    field_simp [nz i,nd]
  cases t
  · exact ⟨weight, inducedUnitSupport_twist p r (centerBraidingTwist_induced p) _ (b i).2⟩
  · obtain ⟨f,nf,eval⟩ := (hb i).2
    refine ⟨?_,centralSignPerm_twist_of_transfer sd (b i).1 (b i).2 nf (eval (signObject sd))⟩
    change centerWeight p (q (b i).1) = _
    rw [← weight]
    unfold centerWeight
    rw [centralSignPerm_dimension, neg_div, neg_sq]

-- Retain the original argument names for existing callers.
set_option linter.unusedVariables false in
/-- For a full character table the constituents and their sign translates
are distinct. Both copies have weight `1/f²`. Their twists are respectively
one and the value of the character at the negative unit. -/
theorem characterTwistAtoms {ι : Type*} [Fintype ι]
    (χ : ι → GrothendieckRing (Cover sd) →+* ℂ)
    (card : Fintype.card ι = Fintype.card (SimpleClass (Cover sd)))
    (sep : ∀ i j, i ≠ j → ∃ l : SimpleClass (Cover sd),
      χ i (GrothendieckRing.of l.rep) ≠ χ j (GrothendieckRing.of l.rep)) :
    let p := coverPivotal sd
    let r := ribbonCenterOfSpherical ℂ p (coverPivotal_spherical sd)
    ∃ a : Bool × ι ↪ SimpleClass (Center (Cover sd)), ∀ t i,
      centerWeight p (a (t,i)) = (codegree (χ i))⁻¹ ^ 2 ∧
      twistScalar ℂ r (a (t,i)) = if t then χ i (GrothendieckRing.of (signObject sd)) else 1 := by
  apply partialCharacterTwistAtoms sd χ
  intro i j eq
  by_contra ne
  obtain ⟨l,diff⟩ := sep i j ne
  exact diff (DFunLike.congr_fun eq _)

end CatLib.SelfDualSphericalization
