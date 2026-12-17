/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 20:28:24 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.FixedInvertible
public import CatLib.FusionCategory.Center.InducedPartialCharacters
public import CatLib.FusionCategory.Center.Fusion
public import CatLib.FusionCategory.Sphericalization.CodegreeQuotient
public import CatLib.FusionCategory.Sphericalization.Rules
public import CatLib.FusionCategory.Center.InducedUnitCharacters

/-! # The two central simples forced by a fixed invertible -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory CategoryTheory.MonoidalCategory CatLib.FusionCenter
open CatLib.SelfDualSphericalization
open scoped Classical
set_option backward.isDefEq.respectTransparency false
open scoped CatLib.SelfDualSphericalization.Cover
attribute [local instance] centerRigid
attribute [local instance] fusionCategory_center

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- The two codegree-four characters give distinct constituents of the induced unit,
each with half the squared dimension of the base. -/
theorem FixedCharacters.central_pair {sd : SelfDualSimples C} {e : Fin 4 ≃ SimpleClass C}
    [Fintype (SimpleClass (Cover sd))] [IsFusionCategory ℂ (Center (Cover sd))]
    [Fintype (SimpleClass (Center (Cover sd)))] (h : FixedCharacters sd e) :
    ∃ b : Bool ↪ ↥(inducedUnitSupport (C := Cover sd)), ∀ t,
      pivotalDimension ℂ (coverPivotal sd) (b t).1.rep.1 = signedSquaredDimension sd / 2 := by
  let χ (t : Bool) := if t then h.minus else h.plus
  have inj : Function.Injective χ := by
    intro a b eq
    cases a <;> cases b
    · rfl
    · exact (h.distinct eq).elim
    · exact (h.distinct eq.symm).elim
    · rfl
  have cg (t : Bool) : CharacterProjector.codegree (χ t) = 4 := by
    cases t
    · exact h.plus_codegree
    · exact h.minus_codegree
  obtain ⟨b,hb⟩ := InducedUnit.constituents_of_selfDual_characters (coverPivotal sd)
    (coverPivotal_spherical sd) (fun i => cover_selfDual sd i.rep) χ inj
  refine ⟨b, fun t => ?_⟩
  rw [hb,cover_dimension_eq_twice,cg]
  ring

/-- Proposition 5.2, central constituents. Every putative nonspherical category
with a nonunit invertible has these two distinct central simples in the induction
of the tensor unit of its spherical cover. -/
theorem fixed_central_pair_of_nonspherical (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0 = fusionUnitClass ℂ) (inv : IsTensorInvertible (e 1).rep)
    (ns : ¬ AdmitsSphericalStructure C) :
    ∃ b : Bool ↪ SimpleClass (Center (Cover sd)), ∀ t,
      Module.finrank ℂ ((b t).rep.1 ⟶ 𝟙_ (Cover sd)) = 1 ∧
      twistScalar ℂ (ribbonCenterOfSpherical ℂ (coverPivotal sd) (coverPivotal_spherical sd)) (b t) = 1 ∧
      pivotalDimension ℂ (coverPivotal sd) (b t).rep.1 = signedSquaredDimension sd / 2 := by
  let : Finite (SimpleClass (Cover sd)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Cover sd))
  let : Finite (SimpleClass (Center (Cover sd))) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Center (Cover sd)))
  obtain ⟨h⟩ := fixed_characters_of_nonspherical sd e hu inv ns
  obtain ⟨b,dim⟩ := h.central_pair
  refine ⟨b.trans (Function.Embedding.subtype _), fun t => ⟨?_,?_,dim t⟩⟩
  · have m := (InducedUnit.multiplicities (coverPivotal sd) (SelfDualSphericalization.coverFusionMultiplicity_comm sd)).2 (b t).1
    simp only [(b t).2, ite_true] at m
    exact (adjointHomLinearEquiv ℂ (inductionAdjunction (C := Cover sd) ℂ).2 (b t).1.rep
      (𝟙_ (Cover sd))).finrank_eq.symm.trans m
  · exact inducedUnitSupport_twist (coverPivotal sd) _ (centerBraidingTwist_induced _) _ (b t).2

end CatLib.RankFour
