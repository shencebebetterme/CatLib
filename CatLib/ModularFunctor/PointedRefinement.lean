/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:55:47 +08:00
-/
module

public import CatLib.Modular.CharacterTranslation
public import CatLib.Modular.MugerNondegeneracy
public import CatLib.FusionCategory.Grading.MonodromyParity
public import CatLib.ModularFunctor.LinkingSurgery
public import CatLib.ModularFunctor.CharacteristicDegrees

/-! # Graded refinements of a pointed surgery sum

The degree of the labelling on the meridians indexes the summands. A
character of the grading group acts by tensoring the label on a single
component. The change in weight is determined by the twist and Hopf
pairing of the lifted character. Only characteristic degrees survive.
These are statements for a given presentation matrix.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularFunctor.GradedSurgery
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {C : Type*} [Category* C]
  [BraidedFusionCategory k C] [Fintype (SimpleClass C)] {G : Type*} [CommGroup G]
  {ι : Type*} [Fintype ι] [LinearOrder ι] {A : Matrix ι ι ℤ}
  (r : RibbonStructure C) (hm : r.IsModular k)
  (hd : ∀ i, ribbonSimpleDimensionOver k r i = 1)
  (γ : FusionGrading k C G)
local notation "W" => colourWeight (twistScalar k r) (RibbonStructure.sMatrix k r) A

/-- A single fixed-degree sum, without the common signature correction. -/
def pointedSector (A : Matrix ι ι ℤ) (y : ι → G) : k :=
  sector (fun x => γ.degree ∘ x) (colourWeight (twistScalar k r) (r.sMatrix k) A) y

variable {c : G}
  (hc : c * c = 1)
  (ht : ∀ χ : G →* kˣ, r.θ.hom.app (γ.characterObject (r.isMugerNondegenerate_of_isModular k hm) χ) =
    (χ c : k) • 𝟙 (γ.characterObject (r.isMugerNondegenerate_of_isModular k hm) χ))
  (ha : A.IsSymm)

include hm hd hc ht ha in
theorem pointed_symmetry [Finite G] :
    HasCharacterSymmetry A c (fun x => γ.degree ∘ x) W :=
  let nd := r.isMugerNondegenerate_of_isModular k hm
  hasCharacterSymmetry_of_labels ha hc (r.sMatrix_comm k)
    (γ.characterTranslate nd) (fun χ => γ.characterTranslate_degree nd χ r ht)
    (fun χ => γ.characterTranslate_twist nd χ r ht)
    (fun χ => γ.characterTranslate_sMatrix nd χ r ht hd)

include hm hd hc ht ha in
theorem pointedSector_zero [Finite G] {y : ι → G} (hy : ¬IsCharacteristic A c y) :
    pointedSector r γ A y = 0 :=
  by_contra fun hn => hy ((pointed_symmetry r hm hd γ hc ht ha).characteristic hn)

/-- Normalized contribution of a fixed meridian degree. -/
def surgerySector (D : kˣ) (A : Matrix ι ι ℤ) (y : ι → G) : k :=
  surgeryScalar D (surgeryAnomaly k r hm D) (Fintype.card ι)
    (-(A.map (Int.cast : ℤ → ℝ)).signature) (pointedSector r γ A y)

include hm hd hc ht ha in
/-- Decomposition for arbitrary characteristic elements, including the identity. -/
theorem pointed_decomposition [Fintype G] (D : kˣ) :
    surgeryScalar D (surgeryAnomaly k r hm D) (Fintype.card ι)
      (-(A.map (Int.cast : ℤ → ℝ)).signature) (pointedColourSum k r A) =
      ∑ y with IsCharacteristic A c y, surgerySector r hm γ D A y := by
  have h := (pointed_symmetry r hm hd γ hc ht ha).decomposition
    (↑(D ^ (-(Fintype.card ι : ℤ) - 1)) : k)
  rw [pointedColourSum, surgeryScalar, h, Finset.sum_mul]
  rfl

include hm hd hc ht ha in
/-- For a matrix presenting an abelian group, a choice of base degree changes
the index set to the characters of that group with values in `G`. -/
theorem pointed_decomposition_of_presentation [Fintype G] {H : Type*} [AddCommGroup H]
    {φ : (ι → ℤ) →+ H} (hp : A.Presents φ) [Fintype (H →+ Additive G)]
    {z : ι → G} (hz : IsCharacteristic A c z) (D : kˣ) :
    surgeryScalar D (surgeryAnomaly k r hm D) (Fintype.card ι)
      (-(A.map (Int.cast : ℤ → ℝ)).signature) (pointedColourSum k r A) =
      ∑ f : H →+ Additive G, surgerySector r hm γ D A
        (fun i => (f (φ (Pi.single i 1))).toMul * z i) :=
  (pointed_decomposition r hm hd γ hc ht ha D).trans (sum_characteristic ha hp hz _)

include hd ha in
/-- Trivial twists give the ordinary kernel equation on meridian degrees. -/
theorem cohomological_decomposition [Fintype G]
    (hb : ∀ χ : G →* kˣ, r.θ.hom.app (γ.characterObject (r.isMugerNondegenerate_of_isModular k hm) χ) = 𝟙 _)
    (D : kˣ) :
    surgeryScalar D (surgeryAnomaly k r hm D) (Fintype.card ι)
      (-(A.map (Int.cast : ℤ → ℝ)).signature) (pointedColourSum k r A) =
      ∑ y : ι → G with (∀ i, ∏ j, y j ^ A i j = 1), surgerySector r hm γ D A y := by
  simpa only [IsCharacteristic, one_zpow] using pointed_decomposition r hm hd γ
    (one_mul (1 : G)) (by intro χ; rw [hb, map_one, Units.val_one, one_smul]; rfl) ha D

include hd ha in
/-- A square-one object with twist minus one gives the sign refinement. -/
theorem sign_decomposition {f : C} (hs : Nonempty (f ⊗ f ≅ 𝟙_ C))
    (hf : r.θ.hom.app f = (-1 : k) • 𝟙 f) (D : kˣ) :
    surgeryScalar D (surgeryAnomaly k r hm D) (Fintype.card ι)
      (-(A.map (Int.cast : ℤ → ℝ)).signature) (pointedColourSum k r A) =
      ∑ s with IsCharacteristicSublink A s,
        surgerySector r hm ((monodromyParity hs).grading k) D A (sublinkEquiv s) :=
  (pointed_decomposition r hm hd _ (show (-1 : ℤˣ) * -1 = 1 by decide)
    (monodromyParity.character_twist k hs (r.isMugerNondegenerate_of_isModular k hm) r hf)
    ha D).trans (sum_characteristic_sublinks A _)

end CatLib.ModularFunctor.GradedSurgery
