/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:52:45 +08:00
-/
module

public import CatLib.TwoCategory.Morita.Ordered.Center.Drinfeld
public import CatLib.TwoCategory.Morita.Ordered.Center.Transport
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-! # Braided Morita invariance of the ordered center

For inverse bimodules `x : S ⟶ T` and `y : T ⟶ S` the Drinfeld centers
of the monoidal corners are braided equivalent. The forward functor
sends `Z` to the central bimodule with underlying object `y ≫ Z.1 ≫ x`.
The inverse uses the opposite conjugation. Both have braided structures
and their unit and counit are monoidal transformations.

Equivalences in the external module bicategory yield the same
construction by the ordered Eilenberg–Watts comparison. Compare
Schauenburg, *The monoidal center construction and bimodules*, and
EGNO §8.12 on Morita equivalence and Drinfeld centers.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray.Ordered.Alg
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
universe u
variable {P : Type u} [PartialOrder P] [Monoid P] [MulLeftMono P] [MulRightMono P]
    {S T U V : Alg P}

open MonoidalCategory

attribute [local instance] endThin drinfeldThin

section
variable (x : S ⟶ T) (y : T ⟶ S) (hx : x ≫ y = 𝟙 S) (hy : y ≫ x = 𝟙 T)

/-- Conjugation as an equivalence of the two ordered centers. -/
def cornerEquivalence (hx : x ≫ y = 𝟙 S) (hy : y ≫ x = 𝟙 T) :
    S.cornerCenter ≌ T.cornerCenter :=
  (transportCenter x y hx hy).equivalence

instance cornerEquivalence_braided :
    (cornerEquivalence x y hx hy).functor.Braided :=
  braidedOfThin _ (transportCenter_one x y hx hy) (transportCenter_mul x y hx hy)

instance cornerEquivalence_inverse_braided :
    (cornerEquivalence x y hx hy).inverse.Braided :=
  braidedOfThin _ (transportCenter_one y x hy hx) (transportCenter_mul y x hy hx)

/-- Morita transport in the regular bimodule description of the center. -/
def regularTransportEquivalence (hx : x ≫ y = 𝟙 S) (hy : y ≫ x = 𝟙 T) :
    S.regularEnd ≌ T.regularEnd :=
  (transportRegular x y hx hy).equivalence

instance regularTransportEquivalence_braided :
    (regularTransportEquivalence x y hx hy).functor.Braided :=
  braidedOfThin _ (transportRegular_one x y hx hy) (transportRegular_mul x y hx hy)

instance regularTransportEquivalence_inverse_braided :
    (regularTransportEquivalence x y hx hy).inverse.Braided :=
  braidedOfThin _ (transportRegular_one y x hy hx) (transportRegular_mul y x hy hx)

/-- Braided Morita equivalence of the actual Drinfeld centers, obtained
by reading a half-braiding as commutation and conjugating the corner. -/
def centerEquivalence (hx : x ≫ y = 𝟙 S) (hy : y ≫ x = 𝟙 T) :
    Center (EndMonoidal S) ≌ Center (EndMonoidal T) :=
  ((drinfeldEquivalence S).trans (cornerEquivalence x y hx hy)).trans
    (drinfeldEquivalence T).symm

theorem centerEquivalence_obj (Z : Center (EndMonoidal S)) :
    ((centerEquivalence x y hx hy).functor.obj Z).1 = y ≫ Z.1 ≫ x := rfl

theorem centerEquivalence_val (Z : Center (EndMonoidal S)) :
    ((centerEquivalence x y hx hy).functor.obj Z).1.val =
      x.val * Z.1.val * y.val := rfl

/-- The transported central object is characterized by intertwining
the two actions on the given Morita bimodule. -/
theorem centerEquivalence_obj_eq_iff (Z : Center (EndMonoidal S)) (W : Center (EndMonoidal T)) :
    (centerEquivalence x y hx hy).functor.obj Z = W ↔ x ≫ W.1 = Z.1 ≫ x := by
  constructor
  · rintro rfl
    exact cancel_pair x y hx (Z.1 ≫ x)
  · intro h
    apply center_ext
    rw [centerEquivalence_obj, ← h, cancel_pair y x hy]

/-- On arrows the conjugation is left and right whiskering. -/
theorem centerEquivalence_map {Z W : Center (EndMonoidal S)} (f : Z ⟶ W) :
    ((centerEquivalence x y hx hy).functor.map f).f =
      Bicategory.whiskerLeft y (Bicategory.whiskerRight f.f x) := Subsingleton.elim _ _

instance centerEquivalence_braided : (centerEquivalence x y hx hy).functor.Braided :=
  inferInstanceAs (((drinfeldEquivalence S).functor ⋙ (cornerEquivalence x y hx hy).functor) ⋙
    (drinfeldEquivalence T).inverse).Braided

instance centerEquivalence_inverse_braided : (centerEquivalence x y hx hy).inverse.Braided :=
  inferInstanceAs ((drinfeldEquivalence T).functor ⋙
    ((cornerEquivalence x y hx hy).inverse ⋙ (drinfeldEquivalence S).inverse)).Braided

instance centerEquivalence_unit_monoidal :
    (centerEquivalence x y hx hy).unit.IsMonoidal where
  unit := Subsingleton.elim _ _
  tensor _ _ := Subsingleton.elim _ _

instance centerEquivalence_counit_monoidal :
    (centerEquivalence x y hx hy).counit.IsMonoidal where
  unit := Subsingleton.elim _ _
  tensor _ _ := Subsingleton.elim _ _

/-- Evaluation and conjugation agree with transport of equivariant
endomorphisms of the regular bimodule, on each object. -/
theorem regularCenter_naturality (Z : Center (EndMonoidal S)) :
    (regularCenter T).functor.obj ((centerEquivalence x y hx hy).functor.obj Z) =
      (regularTransportEquivalence x y hx hy).functor.obj ((regularCenter S).functor.obj Z) :=
  (transportRegular_translate x y hx hy (centralElement Z)).symm

/-- A 2-categorical form of the equivalence on the locally discrete
centers. Its underlying map preserves products and unit by the equalities
`transportCenter_mul` and `transportCenter_one`. -/
def centerBiequivalence (hx : x ≫ y = 𝟙 S) (hy : y ≫ x = 𝟙 T) :
    Biequivalence (LocallyDiscrete S.cornerCenter) (LocallyDiscrete T.cornerCenter) :=
  liftEquivalence (transportCenter x y hx hy)

end

/-- The inverse equations for a given equivalence of algebras supply
the braided equivalence of Drinfeld centers. -/
def centerOfEquivalence (e : Bicategory.Equivalence S T) :
    Center (EndMonoidal S) ≌ Center (EndMonoidal T) :=
  centerEquivalence e.hom e.inv (inverse_pair e).1 (inverse_pair e).2

instance centerOfEquivalence_braided (e : Bicategory.Equivalence S T) :
    (centerOfEquivalence e).functor.Braided :=
  centerEquivalence_braided _ _ _ _

/-- An external equivalence of module categories gives inverse
bimodules by evaluating at the regular objects. -/
def ofModuleEquivalence (e : Bicategory.Equivalence (modOf S) (modOf T)) :
    Bicategory.Equivalence S T := by
  let x := (onHom S T).symm e.hom
  let y := (onHom T S).symm e.inv
  have hx : x ≫ y = 𝟙 S := by
    apply (onHom S S).injective
    rw [onHom_comp, onHom_id, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]
    exact e.unit.to_eq.symm
  have hy : y ≫ x = 𝟙 T := by
    apply (onHom T T).injective
    rw [onHom_comp, onHom_id, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]
    exact e.counit.to_eq
  exact Bicategory.Equivalence.mkOfAdjointifyCounit (f := x) (g := y)
    (eqToIso hx.symm) (eqToIso hy)

/-- Equivalence of the ordered module categories implies braided
equivalence of the centers of the two corners. -/
def centerOfModuleEquivalence (e : Bicategory.Equivalence (modOf S) (modOf T)) :
    Center (EndMonoidal S) ≌ Center (EndMonoidal T) :=
  centerOfEquivalence (ofModuleEquivalence e)

instance centerOfModuleEquivalence_braided
    (e : Bicategory.Equivalence (modOf S) (modOf T)) :
    (centerOfModuleEquivalence e).functor.Braided :=
  centerOfEquivalence_braided _

end CatLib.TwoCategory.Gray.Ordered.Alg
