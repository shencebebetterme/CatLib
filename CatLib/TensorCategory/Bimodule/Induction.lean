/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, R1447.
-/
module

public import CatLib.CategoryTheory.Bicategory.TwoCore
public import CatLib.TensorCategory.Bimodule.CentralShiftTensor
public import CatLib.TensorCategory.Module.AlgebraMorita
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-! # Morita invariance of induced bimodule multiplicities

An invertible bimodule transports the bulk fields of either algebra to
maps out of its own central shift. This gives a linear equivalence before
taking dimensions. The shifts can use arbitrary objects of the center.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Limits

namespace Bimod

attribute [local instance] Bimod.bimodPreadditive Bimod.bimodLinear Bimod.monBicategory

variable {C : Type*} [Category* C] [MonoidalCategory C] {R S : Mon C}

/-- Changing the parenthesization of the two inductions. -/
def shiftAssoc (U V : Center C) (M : Bimod R S) :
    shiftRight (shiftLeft U M) V ≅ shift U V M :=
  isoOfIso (α_ U.1 M.X V.1) (by dsimp [shift, shiftLeft, shiftRight]; monoidal)
    (by dsimp [shift, shiftLeft, shiftRight]; monoidal)

variable (k : Type*) [Field k] [Preadditive C] [MonoidalPreadditive C]
  [Linear k C] [MonoidalLinear k C]

section Braiding
variable [BraidedCategory C]

/-- The sign records whether the algebra passes over the inserted object. -/
def crossing : Bool → C → Center C
  | true, U => @Center.ofBraidedObj C _ _ (reverseBraiding C) U
  | false, U => Center.ofBraidedObj U

/-- Induce on both sides of a bimodule, with independent crossings. -/
def induce (M : Bimod R S) (s t : Bool) (U V : C) : Bimod R S :=
  shiftRight (shiftLeft (crossing s U) M) (crossing t V)

/-- The bulk field multiplicities. For left and right crossings
`false, true` these are the FRS torus partition coefficients.

See more: ffrs-tft-construction-rcft p.18, frs-tft-construction-rcft p.82 -/
def inductionMultiplicity (s t : Bool) (A : Mon C) (U V : C) : ℕ :=
  Module.finrank k (induce (regular A) s t U V ⟶ regular A)

theorem inductionMultiplicity_eq_finrank_shift (s t : Bool) (A : Mon C) (U V : C) :
    inductionMultiplicity k s t A U V =
      Module.finrank k (shift (crossing s U) (crossing t V) (regular A) ⟶ regular A) :=
  (Linear.homCongr k (shiftAssoc (crossing s U) (crossing t V) (regular A))
    (Iso.refl (regular A))).finrank_eq

end Braiding

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- Transport of bulk fields under a Morita equivalence of algebra objects. -/
theorem linearEquiv_shift_regular_hom (h : CatLib.AlgebraMoritaEquivalent R S) (U V : Center C) :
    Nonempty ((shift U V (regular R) ⟶ regular R) ≃ₗ[k] (shift U V (regular S) ⟶ regular S)) := by
  obtain ⟨M, N, ⟨u⟩, v⟩ := h
  have hM : Bicategory.IsEquivalence (show R ⟶ S from M) := ⟨N, ⟨u.symm⟩, v⟩
  have : (tensorRightFunctor M R).IsEquivalence := hM.postcomp R
  have : (tensorLeftFunctor M S).IsEquivalence := hM.precomp S
  obtain ⟨i⟩ := nonempty_shift_regular_tensorBimod_iso M U V
  obtain ⟨j⟩ := nonempty_tensorBimod_shift_regular_iso M U V
  let f := tensorRightFunctor M R
  let g := tensorLeftFunctor M S
  let e := LinearEquiv.ofBijective (f.mapLinearMap k (X := shift U V (regular R)) (Y := regular R))
    ((Functor.FullyFaithful.ofFullyFaithful f).map_bijective _ _)
  let d := LinearEquiv.ofBijective (g.mapLinearMap k (X := shift U V (regular S)) (Y := regular S))
    ((Functor.FullyFaithful.ofFullyFaithful g).map_bijective _ _)
  exact ⟨(e.trans (Linear.homCongr k i (leftUnitorBimod M))).trans
    (d.trans (Linear.homCongr k j (rightUnitorBimod M))).symm⟩

/-- FRS Morita invariance for all objects and either choice of crossing. -/
theorem inductionMultiplicity_eq [BraidedCategory C] (h : CatLib.AlgebraMoritaEquivalent R S)
    (s t : Bool) (U V : C) :
    inductionMultiplicity k s t R U V = inductionMultiplicity k s t S U V := by
  rw [inductionMultiplicity_eq_finrank_shift, inductionMultiplicity_eq_finrank_shift]
  obtain ⟨e⟩ := linearEquiv_shift_regular_hom k h (crossing s U) (crossing t V)
  exact e.finrank_eq

end Bimod
