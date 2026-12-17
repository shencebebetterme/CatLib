/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:57:06 +08:00
-/
module

public import CatLib.TwoCategory.Morita.Ordered.Center.Invariance
public import CatLib.TwoCategory.Gray.Braided.Ordered
public import CatLib.TwoCategory.Gray.Braided.Preservation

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

/-- Braided Morita invariance for ordered corners with inverse bimodules. -/
def braidedCenterEquivalence : StrictBraidedEquivalence S.centerBraiding T.centerBraiding :=
  Thin.bundle _ (centerBiequivalence_braided x y hx hy)

/-- The reverse bimodule yields a strict inverse on pseudofunctors. -/
theorem centerBiequivalence_inverse :
    (centerBiequivalence x y hx hy).functor.comp (centerBiequivalence y x hy hx).functor =
      Pseudofunctor.id _ :=
  pseudofunctor_ext_of_thin fun X =>
    LocallyDiscrete.ext ((transportCenter x y hx hy).symm_apply_apply X.as)

end Alg
end Ordered
end CatLib.TwoCategory.Gray
