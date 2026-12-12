module

public import CatLib.TwoCategory.Morita.Ordered.Center.Invariance
public import CatLib.TwoCategory.Gray.Braided.Ordered

/-! # Braided Morita transport of ordered Gray centers

A monoidal order isomorphism induces a biequivalence of the locally
discrete Gray monoids. It intertwines the tensor pseudofunctors strictly.
We compare the actual crossings, both hexagon modifications and the
symmetry contraction, using thinness only after proving the equalities
of their endpoints. Applied to the corner centers this gives the Gray
version of transport by inverse bimodules.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory
open Bicategory.Prod
set_option backward.isDefEq.respectTransparency false

namespace Thin
variable {A B : Type*} [Bicategory A] [Bicategory B] [Strict A] [Strict B]
    {G : MonoidStructure A} {H : MonoidStructure B}

/-- Apply a pseudofunctor in both tensor slots. -/
def imageTensor (F : A ⥤ᵖ B) (H : MonoidStructure B) : A × A ⥤ᵖ B :=
  (pair ((fst A A).toPseudofunctor.comp F)
    ((snd A A).toPseudofunctor.comp F)).comp H.tensor

/-- Strict preservation of tensor, unit and crossing. The tensor equation
compares the pseudofunctors on all cells and their composition data. -/
structure StrictBraided (F : A ⥤ᵖ B) (b : Braiding G) (c : Braiding H) : Prop where
  /-- The tensor unit is preserved on the nose. -/
  unit : F.obj G.unit = H.unit
  /-- The tensor pseudofunctors commute. -/
  tensor : G.tensor.comp F = imageTensor F H
  /-- The crossing square commutes after identifying the tensor products. -/
  crossing (X Y : A) :
    F.map (b.braid.atPair X Y) ≫
      eqToHom (congrArg (fun K : A × A ⥤ᵖ B => K.obj (Y,X)) tensor) =
    eqToHom (congrArg (fun K : A × A ⥤ᵖ B => K.obj (X,Y)) tensor) ≫
      c.braid.atPair (F.obj X) (F.obj Y)

variable {F : A ⥤ᵖ B} {b : Braiding G} {c : Braiding H}
    [Quiver.IsThin B] [∀ X Y : B, Quiver.IsThin (X ⟶ Y)]

omit [Strict B] in
private theorem uniqueCell {X Y X' Y' : B} {f g : X ⟶ Y} {f' g' : X' ⟶ Y'}
    (u : f ≅ g) (v : f' ≅ g') (hx : X = X') (hy : Y = Y') : HEq u v := by
  subst X' Y'
  obtain rfl : f = f' := Subsingleton.elim _ _
  obtain rfl : g = g' := Subsingleton.elim _ _
  exact heq_of_eq (Iso.ext (Subsingleton.elim _ _))

namespace StrictBraided
variable (h : StrictBraided F b c)
include h

omit [Quiver.IsThin B] [∀ X Y : B, Quiver.IsThin (X ⟶ Y)] in
theorem tensor_obj (X Y : A) : F.obj (G.obj X Y) = H.obj (F.obj X) (F.obj Y) :=
  congrArg (fun K : A × A ⥤ᵖ B => K.obj (X,Y)) h.tensor

/-- The image of the pseudonaturality square is the square for the images. -/
theorem slide {X Y X' Y' : A} (f : X ⟶ X') (g : Y ⟶ Y') :
    HEq (F.map₂Iso (b.braid.slide f g)) (c.braid.slide (F.map f) (F.map g)) :=
  uniqueCell _ _ (h.tensor_obj X Y) (h.tensor_obj Y' X')

/-- Both ways of splitting the second strand give the same 2-cell. -/
theorem hexagonR (X Y Z : A) :
    HEq (F.map₂Iso (b.hex.R X Y Z)) (c.hex.R (F.obj X) (F.obj Y) (F.obj Z)) :=
  uniqueCell _ _ (by rw [h.tensor_obj, h.tensor_obj]) (by rw [h.tensor_obj, h.tensor_obj])

/-- Both ways of splitting the first strand give the same 2-cell. -/
theorem hexagonS (X Y Z : A) :
    HEq (F.map₂Iso (b.hex.S X Y Z)) (c.hex.S (F.obj X) (F.obj Y) (F.obj Z)) :=
  uniqueCell _ _ (by rw [h.tensor_obj, h.tensor_obj]) (by rw [h.tensor_obj, h.tensor_obj])

/-- A strict braided map into a thin Gray monoid also preserves the
contraction of the double crossing. -/
theorem contraction (s : Symmetry b) (t : Symmetry c) (X Y : A) :
    HEq (F.map₂Iso (s.contraction.cell X Y)) (t.contraction.cell (F.obj X) (F.obj Y)) :=
  uniqueCell _ _ (h.tensor_obj X Y) (h.tensor_obj X Y)

end StrictBraided
end Thin

namespace Ordered
attribute [local instance] orderedThin

/-- An order isomorphism preserving the unit and product gives a strict
braided map for any braidings on the associated Gray monoids. -/
theorem lift_strictBraided {M N : Type*} [PartialOrder M] [Monoid M] [MulLeftMono M]
    [MulRightMono M] [PartialOrder N] [Monoid N] [MulLeftMono N] [MulRightMono N]
    (e : M ≃o N) (h₁ : e 1 = 1) (h₂ : ∀ x y, e (x * y) = e x * e y)
    (b : Braiding (gray M)) (c : Braiding (gray N)) :
    Thin.StrictBraided (liftEquivalence e).functor b c where
  unit := LocallyDiscrete.ext h₁
  tensor := pseudofunctor_ext_of_thin fun p => LocallyDiscrete.ext (h₂ p.1.as p.2.as)
  crossing _ _ := Subsingleton.elim _ _

namespace Alg
variable {P : Type*} [PartialOrder P] [Monoid P] [MulLeftMono P] [MulRightMono P]
    {S T : Alg P} (x : S ⟶ T) (y : T ⟶ S) (hx : x ≫ y = 𝟙 S) (hy : y ≫ x = 𝟙 T)

/-- The crossing from the centrality of the two factors. -/
def centerBraiding (S : Alg P) : Braiding (gray S.cornerCenter) :=
  braidingOfComm mul_comm

/-- The double crossing cancels in the ordered model. -/
def centerSymmetry (S : Alg P) : Symmetry S.centerBraiding :=
  symmetryOfComm mul_comm

/-- Evaluation at the regular unit identifies the braided centers. -/
theorem regularBiequivalence_braided (S : Alg P) :
    Thin.StrictBraided S.regularBiequivalence.functor S.centerBraiding
      (braidingOfComm (mul_comm (G := S.regularEnd))) :=
  lift_strictBraided (regularOrderIso S) translate_one translate_mul _ _

/-- The biequivalence induced by inverse bimodules respects the unit,
tensor pseudofunctor and the symmetric Gray crossing. -/
theorem centerBiequivalence_braided :
    Thin.StrictBraided (centerBiequivalence x y hx hy).functor S.centerBraiding T.centerBraiding :=
  lift_strictBraided _ (transportCenter_one x y hx hy) (transportCenter_mul x y hx hy) _ _

/-- The reverse bimodule yields a strict inverse on pseudofunctors. -/
theorem centerBiequivalence_inverse :
    (centerBiequivalence x y hx hy).functor.comp (centerBiequivalence y x hy hx).functor =
      Pseudofunctor.id _ :=
  pseudofunctor_ext_of_thin fun X =>
    LocallyDiscrete.ext ((transportCenter x y hx hy).symm_apply_apply X.as)

end Alg
end Ordered
end CatLib.TwoCategory.Gray
