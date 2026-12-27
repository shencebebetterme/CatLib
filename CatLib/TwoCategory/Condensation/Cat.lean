/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:03:43 +08:00
-/
module

public import CatLib.TwoCategory.Condensation.Splitting
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat

/-! # Splitting ordinary separable monads in the bicategory of categories

The retractions of free algebras onto individual algebras assemble to a
natural section of the free–forgetful counit. In `Cat` this gives a
2-condensation through the Eilenberg–Moore category. Its multiplication
and comultiplication recover the given monad multiplication and the
specified separation, including the choice of section.

The natural section works in arbitrary universes. The bicategorical
construction uses compatible universes for the two objects of `Cat`.

The free–forgetful adjunction is Mathlib's `Monad.adj`, following
Riehl, *Category Theory in Context*, Lemma 5.2.8. For separable
splittings see Douglas–Reutter, *Fusion 2-categories and a state-sum
invariant for 4-manifolds*, §1.3.
-/

@[expose] public section
namespace CatLib.MonadSeparation
open CategoryTheory TwoCategory
universe v u

section
variable {C : Type u} [Category.{v} C] {T : Monad C} (s : MonadSeparation T)

/-- The algebra maps `R ⟶ T.free.obj R.A` are natural in `R`. -/
def counitSection : 𝟭 T.Algebra ⟶ T.forget ⋙ T.free where
  app R := (s.freeRetract R).i
  naturality {R S} f := by
    apply Monad.Algebra.Hom.ext
    exact s.liftMap_naturality R f

/-- The free–forgetful counit has section `s.counitSection`, so that
`s.counitSection ≫ T.adj.counit = 𝟙 _`. -/
@[reassoc (attr := simp)]
theorem counitSection_counit : s.counitSection ≫ T.adj.counit = 𝟙 _ := by
  apply NatTrans.ext
  funext R
  have h : T.adj.counit.app R = (s.freeRetract R).r := by
    apply Monad.Algebra.Hom.ext
    change T.map (𝟙 R.A) ≫ R.a = R.a
    simp
  rw [NatTrans.comp_app, h]
  exact (s.freeRetract R).retract

end

variable {C : Type (max u v)} [Category.{v} C] {T : Monad C} (s : MonadSeparation T)

/-- The adjunction `T.free ⊣ T.forget` with section `s.counitSection`. -/
def freeAdjunction : SeparableAdjunction T.free.toCatHom T.forget.toCatHom where
  toAdjunction := T.adj.toCat
  section_ := s.counitSection.toCatHom₂
  section_counit := Cat.Hom₂.ext s.counitSection_counit

/-- The ordinary separable monad on `C` as a separable monad on `Cat.of C`. -/
def toSeparableMonad : SeparableMonad (T : C ⥤ C).toCatHom :=
  s.freeAdjunction.toSeparableMonad

/-- At `X` the induced unit is the original `T.η.app X`. -/
@[simp] theorem toSeparableMonad_unit (X : C) :
    s.toSeparableMonad.monad.one.toNatTrans.app X = T.η.app X := by
  exact Category.comp_id _

/-- At `X` the induced product is the original `T.μ.app X`. -/
@[simp] theorem toSeparableMonad_mul (X : C) :
    s.toSeparableMonad.monad.mul.toNatTrans.app X = T.μ.app X := by
  change s.freeAdjunction.toCondensation.mul.toNatTrans.app X = _
  rw [Condensation.mul_eq]
  simp [SeparableAdjunction.toCondensation, freeAdjunction]
  rfl

/-- At `X` the induced coproduct is the specified `s.sectionMap.app X`. -/
@[simp] theorem toSeparableMonad_comul (X : C) :
    s.toSeparableMonad.toCondensationMonad.comul.toNatTrans.app X = s.sectionMap.app X := by
  change s.freeAdjunction.toCondensation.comul.toNatTrans.app X = _
  rw [Condensation.comul_eq]
  simp [SeparableAdjunction.toCondensation, freeAdjunction, counitSection, freeRetract]
  rfl

/-- The Eilenberg–Moore category `T.Algebra` splits the 2-condensation
monad in `Cat` via `T.free` and `T.forget`. -/
def algebraSplitting : s.toSeparableMonad.toCondensationMonad.Splitting :=
  s.freeAdjunction.toCondensation.splitting

/-- The splitting object is `Cat.of T.Algebra`. -/
@[simp] theorem algebraSplitting_target :
    s.algebraSplitting.target = Cat.of T.Algebra := rfl

end CatLib.MonadSeparation

namespace CatLib.TwoCategory.SeparableMonad
open CategoryTheory Bicategory
universe v u

section
variable {C : Cat.{v, u}} {e : C ⟶ C} (s : SeparableMonad e)

/-- A separable monad in `Cat` determines an ordinary monad. In the
composition convention of `Cat`, the monoid right unit law gives the
ordinary monad left unit law. -/
def toMonad : Monad C where
  toFunctor := e.toFunctor
  η := s.monad.one.toNatTrans
  μ := s.monad.mul.toNatTrans
  assoc X := by
    have h : s.monad.mul ▷ e ≫ s.monad.mul =
        (α_ e e e).hom ≫ e ◁ s.monad.mul ≫ s.monad.mul := s.monad.mul_assoc
    simpa using congr($(h).toNatTrans.app X)
  left_unit X := by
    have h : e ◁ s.monad.one ≫ s.monad.mul = (ρ_ e).hom := s.monad.mul_one
    simpa using congr($(h).toNatTrans.app X)
  right_unit X := by
    have h : s.monad.one ▷ e ≫ s.monad.mul = (λ_ e).hom := s.monad.one_mul
    simpa using congr($(h).toNatTrans.app X)

/-- The two bicategorical Frobenius laws and the special law give
precisely a bimodule section for the ordinary monad. -/
def toMonadSeparation : MonadSeparation s.toMonad where
  sectionMap := s.toCondensationMonad.comul.toNatTrans
  section_mul X := congr($(s.toCondensationMonad.special).toNatTrans.app X)
  left_linear X := by
    simpa [toCondensationMonad, toMonad] using
      congr($(s.toCondensationMonad.right_linear).toNatTrans.app X)
  right_linear X := by
    simpa [toCondensationMonad, toMonad] using
      congr($(s.toCondensationMonad.left_linear).toNatTrans.app X)

end

variable {C : Cat.{v, max u v}} {e : C ⟶ C} (s : SeparableMonad e)

/-- Any separable monad in `Cat` splits through `s.toMonad.Algebra`, with
compatibility for `s.toCondensationMonad.comul`. No completeness hypothesis on `C` is needed. -/
def splittingInCat : s.toCondensationMonad.Splitting where
  target := Cat.of s.toMonad.Algebra
  condensation := s.toMonadSeparation.freeAdjunction.toCondensation
  iso := Iso.refl e
  mul := by
    change s.toMonadSeparation.toSeparableMonad.monad.mul ≫ 𝟙 e =
      𝟙 e ▷ e ≫ e ◁ 𝟙 e ≫ s.monad.mul
    erw [Category.comp_id, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.id_comp]
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext X
    exact s.toMonadSeparation.toSeparableMonad_mul X
  comul := by
    change s.toMonadSeparation.toSeparableMonad.toCondensationMonad.comul ≫ 𝟙 e ▷ e ≫ e ◁ 𝟙 e =
      𝟙 e ≫ s.toCondensationMonad.comul
    erw [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id, Category.id_comp]
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext X
    exact s.toMonadSeparation.toSeparableMonad_comul X

/-- In `Cat`, separability of a unital monad is equivalent to having a
separable splitting. This does not assume all nonunital monads split. -/
theorem separable_iff_splits_in_cat (e : C ⟶ C) [m : MonObj e] :
    IsSeparableAlgebraObject e ↔ Nonempty (SeparableSplitting m) := by
  constructor
  · rintro ⟨d, lin, sp⟩
    let t := SeparableMonad.mk m ⟨d, lin, sp⟩
    exact ⟨t.separableSplitting t.splittingInCat⟩
  · rintro ⟨s⟩
    exact s.isSeparable

end CatLib.TwoCategory.SeparableMonad
