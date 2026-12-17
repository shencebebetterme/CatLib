/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:49:34 +08:00
-/
module

public import CatLib.TwoCategory.Local.Ordered.Morita
public import Mathlib.Algebra.Order.Hom.Monoid

/-! # Condensation and interfaces inside Morita-equivalent ordered centers

The ambient monoid `P` here may be noncommutative. Each corner center
is a commutative ordered monoid. We transport algebras and their
interfaces across center conjugation, then compare local modules over
corresponding algebras, with their braidings and induction functors.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray.Ordered.Alg
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
universe u
variable {P : Type u} [PartialOrder P] [Monoid P] [MulLeftMono P] [MulRightMono P]
    {S T U V : Alg P}
attribute [local instance] orderedThin

section Change
variable {Q : Type*} [PartialOrder Q] [Monoid Q] [MulLeftMono Q] [MulRightMono Q]
    (e : P ≃*o Q)

/-- Transport an algebra, using the monotonicity and product law of `e`. -/
def change (S : Alg P) : Alg Q :=
  ⟨e S.obj, algebra
    ((map_one e).symm.le.trans (e.toOrderIso.monotone (unit_le S.alg)))
    (by rw [← map_mul, idem S.alg])⟩

@[simp] theorem change_obj (S : Alg P) : (change e S).obj = e S.obj := rfl

/-- Transport commutes with both actions and preserves the hom orders. -/
def changeHom (S T : Alg P) : (S ⟶ T) ≃o (change e S ⟶ change e T) where
  toFun x := ⟨e x.val, by rw [change_obj, ← map_mul, x.property.1],
    by rw [change_obj, ← map_mul, x.property.2]⟩
  invFun y := ⟨e.symm y.val, by
    apply e.injective
    rw [map_mul]
    change e T.obj * e (e.symm y.val) = e (e.symm y.val)
    rw [e.apply_symm_apply]
    exact y.property.1, by
    apply e.injective
    rw [map_mul]
    change e (e.symm y.val) * e S.obj = e (e.symm y.val)
    rw [e.apply_symm_apply]
    exact y.property.2⟩
  left_inv _ := Subtype.ext (e.symm_apply_apply _)
  right_inv _ := Subtype.ext (e.apply_symm_apply _)
  map_rel_iff' := e.map_le_map_iff'

theorem changeHom_comp (x : S ⟶ T) (y : T ⟶ U) :
    changeHom e S U (x ≫ y) = changeHom e S T x ≫ changeHom e T U y :=
  Subtype.ext (map_mul e y.val x.val)

/-- Change the ambient monoid in the bicategory of algebras and
interfaces. The compositor identifies their relative tensor products. -/
def changeFunctor : Alg P ⥤ᵖ Alg Q where
  obj := change e
  map {S T} := changeHom e S T
  map₂ {S T} _ _ u := homOfLE ((changeHom e S T).monotone (leOfHom u))
  map₂_id _ := Subsingleton.elim _ _
  map₂_comp _ _ := Subsingleton.elim _ _
  mapId _ := Iso.refl _
  mapComp x y := eqToIso (changeHom_comp e x y)
  map₂_whisker_left _ _ _ _ := Subsingleton.elim _ _
  map₂_whisker_right _ _ := Subsingleton.elim _ _
  map₂_associator _ _ _ := Subsingleton.elim _ _
  map₂_left_unitor _ := Subsingleton.elim _ _
  map₂_right_unitor _ := Subsingleton.elim _ _

/-- Transport is a biequivalence of the entire interface bicategories. -/
def changeEquivalence : Biequivalence (Alg P) (Alg Q) where
  functor := changeFunctor e
  isBiequivalence := {
    onHom := fun S T =>
      inferInstanceAs (changeHom e S T).equivalence.functor.IsEquivalence
    onObjects := fun D => by
      refine ⟨change e.symm D, ?_⟩
      have h : (changeFunctor e).obj (change e.symm D) = D :=
        eq_of_obj (e.apply_symm_apply D.obj)
      rw [h]
      exact ⟨Bicategory.Equivalence.id _⟩ }

variable (b : Braiding (gray P)) (c : Braiding (gray Q)) (S : Alg P)

/-- A local object is carried to the local object on the image carrier. -/
def changeLocal : S.Local b ≃o (change e S).Local c where
  toFun m := Local.ofFixed _ _ (e m.obj) (by rw [change_obj, ← map_mul, m.fixedRight])
  invFun n := Local.ofFixed _ _ (e.symm n.obj) (by
    apply e.injective
    rw [map_mul]
    change e (e.symm n.obj) * e S.obj = e (e.symm n.obj)
    rw [e.apply_symm_apply]
    exact n.fixedRight)
  left_inv _ := Local.ext (e.symm_apply_apply _)
  right_inv _ := Local.ext (e.apply_symm_apply _)
  map_rel_iff' := e.map_le_map_iff'

/-- The comparison on local modules is strictly braided. -/
def changeLocalBraided :
    StrictBraidedEquivalence (Local.braiding S b) (Local.braiding (change e S) c) :=
  Thin.bundle (liftEquivalence (changeLocal e b c S))
    (lift_strictBraided _ (Local.ext rfl)
      (fun x y => Local.ext (map_mul e x.obj y.obj)) _ _)

/-- Change of ambient monoid commutes with induction on all cells. -/
theorem change_induction :
    (Local.induction S b).comp (changeLocalBraided e b c S).equiv.functor =
      (liftEquivalence e.toOrderIso).functor.comp (Local.induction (change e S) c) :=
  pseudofunctor_ext_of_thin fun x => LocallyDiscrete.ext (Local.ext (map_mul e x.as S.obj))

end Change

namespace CondensedCenter
variable (x : S ⟶ T) (y : T ⟶ S) (hx : x ≫ y = 𝟙 S) (hy : y ≫ x = 𝟙 T)

/-- Ordered monoid form of the Morita center equivalence. -/
def conjugation (hx : x ≫ y = 𝟙 S) (hy : y ≫ x = 𝟙 T) : S.cornerCenter ≃*o T.cornerCenter where
  toEquiv := (transportCenter x y hx hy).toEquiv
  map_le_map_iff' := (transportCenter x y hx hy).map_rel_iff
  map_mul' := transportCenter_mul x y hx hy

/-- The conjugate algebra under an invertible interface. -/
def carry (hx : x ≫ y = 𝟙 S) (hy : y ≫ x = 𝟙 T) (A : Alg S.cornerCenter) :
    Alg T.cornerCenter :=
  change (conjugation x y hx hy) A

theorem carry_val (A : Alg S.cornerCenter) :
    (carry x y hx hy A).obj.val.val = x.val * A.obj.val.val * y.val := rfl

/-- A Morita equivalence transports the entire bicategory of condensable
ordered algebras and interfaces in the centers. -/
def interfaces (hx : x ≫ y = 𝟙 S) (hy : y ≫ x = 𝟙 T) :
    Biequivalence (Alg S.cornerCenter) (Alg T.cornerCenter) :=
  changeEquivalence (conjugation x y hx hy)

/-- Local modules over corresponding algebras in the two centers form
strictly braided equivalent Gray monoids. -/
def braided (A : Alg S.cornerCenter) :
    StrictBraidedEquivalence (Local.braiding A S.centerBraiding)
      (Local.braiding (carry x y hx hy A) T.centerBraiding) :=
  changeLocalBraided (conjugation x y hx hy) _ _ A

/-- The original center biequivalence intertwines both free inductions. -/
theorem induction (A : Alg S.cornerCenter) :
    (Local.induction A S.centerBraiding).comp (braided x y hx hy A).equiv.functor =
      (centerBiequivalence x y hx hy).functor.comp
        (Local.induction (carry x y hx hy A) T.centerBraiding) :=
  change_induction (conjugation x y hx hy) _ _ A

end CondensedCenter
end CatLib.TwoCategory.Gray.Ordered.Alg
