/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Module.SeparableFunctor
public import CatLib.CategoryTheory.Bicategory.IdempotentCompletion
public import CatLib.CategoryTheory.Bicategory.MonoidalDelooping
public import CatLib.TensorCategory.Existence
public import CatLib.TensorCategory.Module.AlgebraObjects
public import Mathlib.CategoryTheory.Monoidal.Bimod
public import Mathlib.CategoryTheory.Monoidal.Opposite.Mon

@[expose] public section
open CatLib
/-!
# The idempotent completion of a delooping

The delooping of a monoidal category `A` whose composition is the tensor product written from
right to left is `MonoidalDelooping A`: composing `X` and then `Y` gives `Y ⊗ X`. In its
idempotent completion an object is a separable algebra `R` in `A` and a 1-morphism from `R` to
`S` is an `S`-`R`-bimodule, read off here as Mathlib's `Mon` and `Bimod`.

## Main definitions

* `CategoryTheory.Bicategory.SeparableMonad.algebra`: the algebra of an object.
* `CategoryTheory.Bicategory.SeparableMonad.bimod`: the bimodule of a 1-morphism.
-/

universe w v u

open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open scoped MonObj

namespace CatLib.TensorCategory

/-- Idempotents split in a locally finite category, it being abelian. -/
theorem _root_.CatLib.AdmitsLocallyFinite.isIdempotentComplete (k : Type w) [Field k] (A : Type u) [Category.{v} A]
    [Preadditive A] [Linear k A] [h : AdmitsLocallyFinite k A] :
    CategoryTheory.IsIdempotentComplete A := by
  obtain ⟨_, rfl⟩ := h.abelian
  infer_instance

end CatLib.TensorCategory

namespace CategoryTheory.Bicategory

variable {A : Type u} [Category.{v} A] [MonoidalCategory A]

/-- The hom categories of a delooping are idempotent complete when the monoidal category is. -/
instance [IsIdempotentComplete A] (a b : MonoidalDelooping A) :
    IsIdempotentComplete (a ⟶ b) :=
  (Idempotents.isIdempotentComplete_iff_of_equivalence (mopEquiv A)).1 ‹_›

namespace SeparableMonad

/-- The regular actions of the monad in the monoidal opposite.
This changes only the monoidal instance on the endomorphism category. -/
@[instance_reducible] def mopMonObj (P : SeparableMonad (MonoidalDelooping A)) :
    MonObj (C := Aᴹᵒᵖ) P.p :=
  let m := P.monObj
  { one := m.one, mul := m.mul, one_mul := m.one_mul,
    mul_one := m.mul_one, mul_assoc := m.mul_assoc }

/-- The separable algebra in `A` of an object of the idempotent completion of the delooping of
`A`: the 1-morphism of the separable monad, with its unit and multiplication. It is a separable
algebra by `isSeparableAlgebra_algebra`.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.25
Convention: the delooping composes X and then Y to Y ⊗ X, as in Y ∘ X; separability is a property, that some bimodule section of the multiplication exists, so a separable algebra is given by its underlying algebra, a Mon; every value is separable, by isSeparableAlgebra_algebra beside it. -/
def algebra (P : SeparableMonad (MonoidalDelooping A)) : Mon A :=
  (MonObj.mopEquiv A).inverse.obj (@Mon.mk Aᴹᵒᵖ _ _ P.p P.mopMonObj)

/-- The algebra of an object is separable: a bimodule section of the multiplication of the
monad is one of the multiplication of the algebra. -/
theorem isSeparableAlgebra_algebra (P : SeparableMonad (MonoidalDelooping A)) :
    CatLib.IsSeparableAlgebraObject P.algebra.X :=
  @CatLib.IsSeparableAlgebraObject.unmop A _ _ P.p P.mopMonObj (by
    obtain ⟨d, ⟨hl, hr⟩, hs⟩ := P.separable
    exact ⟨d, ⟨hl, hr⟩, hs⟩)

/-- The `Q`-`P`-bimodule in `A` of a 1-morphism `P ⟶ Q` of the idempotent completion of the
delooping of `A`: its underlying object, the monad of `Q` acting from the left and that of `P`
from the right.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.25 -/
def bimod {P Q : SeparableMonad (MonoidalDelooping A)} (M : MonadBimod P.p Q.p) :
    Bimod Q.algebra P.algebra where
  X := unmop (M.X : Aᴹᵒᵖ)
  actLeft := Quiver.Hom.unmop (C := A) M.actCod
  one_actLeft := by
    have h := congrArg Quiver.Hom.unmop M.actCod_one
    exact (Iso.inv_comp_eq (MonoidalCategory.leftUnitor _)).1 h |>.trans (Category.comp_id _)
  left_assoc := by
    have h := congrArg Quiver.Hom.unmop M.actCod_assoc
    exact h
  actRight := Quiver.Hom.unmop (C := A) M.actDom
  actRight_one := by
    have h := congrArg Quiver.Hom.unmop M.one_actDom
    exact (Iso.inv_comp_eq (MonoidalCategory.rightUnitor _)).1 h |>.trans (Category.comp_id _)
  right_assoc := by
    have h := congrArg Quiver.Hom.unmop M.mul_actDom
    exact h
  middle_assoc := by
    have h := congrArg Quiver.Hom.unmop M.middle_assoc
    exact ((Iso.eq_inv_comp (MonoidalCategory.associator _ _ _)).1 h).symm

end SeparableMonad

end CategoryTheory.Bicategory
