/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 22:27:42 +08:00
-/
module

public import CatLib.Modular.MugerNondegeneracy
public import CatLib.FusionCategory.Center.NondegeneratePairs
public import CatLib.TensorCategory.Ribbon.SMatrix

public import CatLib.FusionCategory.Center.RibbonGenerators
public import CatLib.Modular.CategoricalDimensionQuotient
public import CatLib.FusionCategory.Center.AdjunctionMultiplicities
public import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence

/-! # The two braided embeddings of a modular category in its center -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory BraidedCategory
open scoped Classical
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false

variable {A : Type*} [Category* A] [MonoidalCategory A] [BraidedCategory A]

variable [RigidCategory A] [Abelian A] [Linear ℂ A] [MonoidalPreadditive A]
  [IsFusionCategory ℂ A] [Fintype (SimpleClass A)] (r : RibbonStructure A)

/-- In a ribbon fusion category with separating Hopf characters the unit is
the only transparent simple object. -/
theorem transparent_simple_eq_unit (separate : Function.Injective (hopfLinkCharacter r))
    (i : SimpleClass A) (tr : ∀ j : SimpleClass A, (doubleBraiding i.rep j.rep).hom = 𝟙 _) :
    i = fusionUnitClass ℂ := by
  let := FusionCategory.ofExisting ℂ A
  let P := r.toBraidingTwist.toPivotal
  let d := fun X : A => ribbonTrace ℂ r X (𝟙 _)
  have dim (X : A) : d X = pivotalDimension ℂ P X :=
    ribbonTrace_id_eq_pivotalDimension ℂ r X
  let u := fusionUnitClass (C:=A) ℂ
  have unit : d u.rep = 1 := by
    exact (dim _).trans ((congrArg _ (pivotalDimension_iso P (fusionUnitClassRepIso ℂ))).trans
      (pivotalDimension_unit P))
  have coeff (j : SimpleClass A) : r.sMatrix ℂ i j = d i.rep*d j.rep := by
    rw [dim, dim]
    exact r.sMatrix_of_centralizes ℂ i j (tr j)
  apply separate
  apply DFunLike.ext
  intro x
  let B := simpleBasis (C:=A) ℂ
  rw [←B.sum_repr x]
  simp only [map_sum,map_zsmul]
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (_ • ·)
  rw [show B j = GrothendieckRing.of j.rep from simpleBasis_apply ..,
    hopfLinkCharacter_simple,hopfLinkCharacter_simple,coeff,ModularDimension.sMatrix_vacuum]
  change _ / d i.rep = _ / d u.rep
  rw [unit,div_one,mul_div_cancel_left₀ _ (ribbonDimension_ne_zero r i)]

/-- The two center sections of a modular category have only the vacuum simple
in common. -/
theorem braidedLift_intersection (separate : Function.Injective (hopfLinkCharacter r))
    (i j : SimpleClass A) (e : Center.ofBraidedObj i.rep ≅ (reverseBraided (A:=A)).obj j.rep) :
    i = fusionUnitClass ℂ ∧ j = fusionUnitClass ℂ := by
  have ii := transparent_simple_eq_unit r separate i (fun k => transparent_of_braidedLift_iso e k.rep)
  have ee : i.rep ≅ j.rep := (Center.forget A).mapIso e
  have eq : i=j := i.of_rep.symm.trans ((SimpleClass.of_eq_iff.mpr ⟨ee⟩).trans j.of_rep)
  exact ⟨ii,eq ▸ ii⟩

attribute [local instance] Abelian.hasFiniteBiproducts

/-- Separating Hopf-link characters imply that the entire Müger center consists of sums of units. -/
theorem isMugerNondegenerate_of_separating (separate : Function.Injective (hopfLinkCharacter r)) :
    IsMugerNondegenerate A := by
  let := FusionCategory.ofExisting ℂ A
  let := BraidedFusionCategory.ofExisting ℂ A
  exact (isMugerNondegenerate_iff ℂ).mpr (transparent_simple_eq_unit r separate)


/-! The Hopf-character versions use the same label map and representatives. -/

variable [IsFusionCategory ℂ (Center A)]

theorem braidedSections_hom_finrank (separate : Function.Injective (hopfLinkCharacter r)) (X Y : A) :
    Module.finrank ℂ ((Center.ofBraided A).obj X ⟶ reverseBraided.obj Y) =
      Module.finrank ℂ ((fusionUnitClass ℂ).rep ⟶ X) * Module.finrank ℂ ((fusionUnitClass ℂ).rep ⟶ Y) :=
  Nondegenerate.braidedSections_hom_finrank (K := ℂ) (isMugerNondegenerate_of_separating r separate) X Y

theorem braidedPairObjects_hom_finrank (separate : Function.Injective (hopfLinkCharacter r))
    (i j k l : A) :
    Module.finrank ℂ ((Center.ofBraided A).obj i ⊗ reverseBraided.obj j ⟶
      (Center.ofBraided A).obj k ⊗ reverseBraided.obj l) =
      Module.finrank ℂ (k ⟶ i) * Module.finrank ℂ (j ⟶ l) :=
  Nondegenerate.braidedPairObjects_hom_finrank (K := ℂ) (isMugerNondegenerate_of_separating r separate) i j k l

theorem braidedPair_hom_finrank (separate : Function.Injective (hopfLinkCharacter r))
    (i j k l : SimpleClass A) :
    Module.finrank ℂ ((Center.ofBraided A).obj i.rep ⊗ reverseBraided.obj j.rep ⟶
      (Center.ofBraided A).obj k.rep ⊗ reverseBraided.obj l.rep) =
      (if k=i then 1 else 0) * (if j=l then 1 else 0) :=
  Nondegenerate.braidedPair_hom_finrank (K := ℂ) (isMugerNondegenerate_of_separating r separate) i j k l

theorem braidedPair_simple (separate : Function.Injective (hopfLinkCharacter r)) (i j : SimpleClass A) :
    Simple ((Center.ofBraided A).obj i.rep ⊗ reverseBraided.obj j.rep) :=
  Nondegenerate.braidedPair_simple (K := ℂ) (isMugerNondegenerate_of_separating r separate) i j

def braidedPairLabel (separate : Function.Injective (hopfLinkCharacter r)) :
    SimpleClass A × SimpleClass A → SimpleClass (Center A) :=
  Nondegenerate.braidedPairLabel (K := ℂ) (isMugerNondegenerate_of_separating r separate)

theorem braidedPairLabel_injective (separate : Function.Injective (hopfLinkCharacter r)) :
    Function.Injective (braidedPairLabel r separate) :=
  Nondegenerate.braidedPairLabel_injective (K := ℂ) (isMugerNondegenerate_of_separating r separate)

def braidedPairLabelRepIso (separate : Function.Injective (hopfLinkCharacter r))
    (i j : SimpleClass A) : (braidedPairLabel r separate (i,j)).rep ≅
      (Center.ofBraided A).obj i.rep ⊗ reverseBraided.obj j.rep :=
  Nondegenerate.braidedPairLabelRepIso (K := ℂ) (isMugerNondegenerate_of_separating r separate) i j

theorem braidedPairLabel_fusion (separate : Function.Injective (hopfLinkCharacter r))
    (i j k : SimpleClass A × SimpleClass A) :
    fusionMultiplicity ℂ (braidedPairLabel r separate i).rep (braidedPairLabel r separate j).rep
      (braidedPairLabel r separate k).rep =
      fusionMultiplicity ℂ i.1.rep j.1.rep k.1.rep * fusionMultiplicity ℂ i.2.rep j.2.rep k.2.rep :=
  Nondegenerate.braidedPairLabel_fusion (K := ℂ) (isMugerNondegenerate_of_separating r separate) i j k

variable [Fintype (SimpleClass (Center A))]

set_option linter.unusedVariables false in
/-- The spherical-center indexing agrees with the indexing by nondegeneracy. -/
def braidedPairEquiv (p : PivotalStructure A) (hs : p.IsSpherical)
    (separate : Function.Injective (hopfLinkCharacter r)) (u : RibbonStructure (Center A))
    (hu : CenterTwistInducedBy p u.toBraidingTwist) :
    SimpleClass A × SimpleClass A ≃ SimpleClass (Center A) :=
  Nondegenerate.braidedPairEquiv ℂ (isMugerNondegenerate_of_separating r separate)

@[simp] theorem braidedPairEquiv_apply (p : PivotalStructure A) (hs : p.IsSpherical)
    (separate : Function.Injective (hopfLinkCharacter r)) (u : RibbonStructure (Center A))
    (hu : CenterTwistInducedBy p u.toBraidingTwist) (ij : SimpleClass A × SimpleClass A) :
    braidedPairEquiv r p hs separate u hu ij = braidedPairLabel r separate ij :=
  rfl

end CatLib.FusionCenter
