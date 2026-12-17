/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 20:09:01 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.Descent
public import CatLib.FusionCategory.Center.CharacterProjector
public import CatLib.FusionCategory.Grothendieck.TableCharacter

/-! # Codegree divisibility in the spherical cover

On the double cover both the global dimension and the codegree of a
character pulled back from the base double. Dividing the two identities
realizes the undoubled ratio as the dimension of an actual object.
-/

@[expose] public section
noncomputable section

namespace CatLib.SelfDualSphericalization

open CategoryTheory CategoryTheory.MonoidalCategory CatLib CatLib.FusionCenter
open CatLib.SphericalCover (signScalar uniform signedRepIso uniform_component)
open CatLib.CharacterProjector
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] (sd : SelfDualSimples C)

attribute [local instance] monoidal abelian coverRigid forgetMonoidal coverMonoidalPreadditive coverFusion

def positiveLiftDimension (i : SimpleClass C) : ℂ :=
  quantumDimension ℂ (lift sd i.rep).1.hom

theorem dimension_signed_simple (b : Bool) (i : SimpleClass C) :
    pivotalDimension ℂ (coverPivotal sd) ((simpleClasses sd) (b,i)).rep =
      if b then -positiveLiftDimension sd i else positiveLiftDimension sd i := by
  let p := coverPivotal sd
  let t := comparison sd
  have iso : pivotalDimension ℂ p ((simpleClasses sd) (b,i)).rep =
      pivotalDimension ℂ p (uniform t b i.rep) :=
    congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := Cover sd)).symm
      (pivotalDimension_iso p (signedRepIso t b i))
  rw [iso, coverPivotal_dimension, uniform_component]
  change quantumDimensionLinear ℂ i.rep (signScalar b • t.hom.app i.rep) = _
  rw [map_smul]
  cases b <;> simp [signScalar,t,positiveLiftDimension,quantumDimensionLinear,lift]

variable [Fintype (SimpleClass C)]

def signedSquaredDimension : ℂ := ∑ i : SimpleClass C, positiveLiftDimension sd i ^ 2

theorem cover_dimension_eq_twice [Fintype (SimpleClass (Cover sd))] :
    (∑ j : SimpleClass (Cover sd), pivotalDimension ℂ (coverPivotal sd) j.rep ^ 2) =
      2 * signedSquaredDimension sd := by
  rw [← Equiv.sum_comp (simpleClasses sd), Fintype.sum_prod_type]
  simp [dimension_signed_simple, signedSquaredDimension, two_mul]

/-- A character of the cover with codegree `2f` produces an object of
dimension `E/f`, where `E` is the signed global dimension of the base. -/
theorem signed_codegree_quotient_dimension [Fintype (SimpleClass (Cover sd))]
    (χ : GrothendieckRing (Cover sd) →+* ℂ) {f : ℂ} (hf : f ≠ 0)
    (hc : codegree χ = 2*f) :
    ∃ Y : Cover sd, signedSquaredDimension sd / f = pivotalDimension ℂ (coverPivotal sd) Y := by
  have dual (i : SimpleClass (Cover sd)) :
      χ (GrothendieckRing.of (i.repᘁ : Cover sd)) = χ (GrothendieckRing.of i.rep) :=
    congrArg χ (GrothendieckRing.of_iso (cover_selfDual sd i.rep).some.symm)
  have nz : codegree χ ≠ 0 := hc ▸ mul_ne_zero (by norm_num) hf
  obtain ⟨Y,eq⟩ := quotient_is_dimension (coverPivotal sd) χ dual (coverPivotal_spherical sd) nz
  exact ⟨Y,by simpa only [cover_dimension_eq_twice, hc,
    mul_div_mul_left _ _ (by norm_num : (2:ℂ) ≠ 0)] using eq⟩

/-- Rank-independent ordinary codegree divisibility, before choosing a pivot
on the base. The witness is the image of the lifted character projector. -/
theorem ordinary_codegree_quotient_dimension (χ : GrothendieckRing C →+* ℂ)
    (hf : codegree χ ≠ 0) :
    ∃ Y : Cover sd, signedSquaredDimension sd / codegree χ = pivotalDimension ℂ (coverPivotal sd) Y := by
  classical
  let : Finite (SimpleClass (Cover sd)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Cover sd))
  let t := comparison sd
  let F := SphericalCover.forget (SphericalCover.fourthSquare t)
  obtain ⟨hl,hc⟩ := forgetExact sd
  let : Abelian (SphericalCover (SphericalCover.fourthSquare t)) := SphericalCover.coverAbelian t
  have : (SphericalCover.forget (SphericalCover.fourthSquare t)).PreservesMonomorphisms :=
    inferInstanceAs F.PreservesMonomorphisms
  let ρ := ModularDimension.pullCharacter F χ
  have row (b : Bool) (i : SimpleClass C) :
      ρ (GrothendieckRing.of ((simpleClasses sd) (b,i)).rep) = χ (GrothendieckRing.of i.rep) := by
    have val (X : Cover sd) : ρ (GrothendieckRing.of X) = χ (GrothendieckRing.of X.obj) :=
      GrothendieckRing.lift_of ..
    exact (val _).trans (congrArg χ (GrothendieckRing.of_iso (F.mapIso (signedRepIso t b i))))
  apply signed_codegree_quotient_dimension sd ρ hf
  rw [codegree, ← Equiv.sum_comp (simpleClasses sd), Fintype.sum_prod_type]
  simp [row, codegree, two_mul]

theorem ordinary_codegree_quotient_isIntegral (χ : GrothendieckRing C →+* ℂ) (hf : codegree χ ≠ 0) :
    IsIntegral ℤ (signedSquaredDimension sd / codegree χ) := by
  obtain ⟨Y,hY⟩ := ordinary_codegree_quotient_dimension sd χ hf
  rw [hY]
  exact pivotalDimension_isIntegral ℂ _ Y

end CatLib.SelfDualSphericalization
