/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:40:18 +08:00
-/
module

public import CatLib.TwoCategory.Local.Ordered.Tensor
public import CatLib.TwoCategory.Local.Gray.Algebra
public import CatLib.TensorCategory.Module.AlgebraObjects

/-! # Braided and separable algebras in the ordered model

All ordered algebras are idempotent. Their multiplication is an
equivalence even as a morphism of bimodules. This supplies a split
counit, and gives CatLib's ordinary separability predicate after
passing to the underlying monoidal category. With any Gray braiding
we also obtain the full braided algebra structure of Décoppet–Xu,
Definition 1.5.1 (https://arxiv.org/abs/2307.02843).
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
variable (S : Alg P)

/-- Braidedness with normalized unit and both crossing equations. -/
def braided (b : Braiding (gray P)) : S.alg.Braided b where
  norm := Thin.normalized b
  commute := eqToIso (Subsingleton.elim _ _)
  over := Iso.ext (Subsingleton.elim _ _)
  under := Iso.ext (Subsingleton.elim _ _)
  unit := Iso.ext (Subsingleton.elim _ _)

/-- The free regular bimodule on the tensor unit, with its outer
actions. Its carrier is `S.obj * S.obj`. -/
def square : Interface S S :=
  (interfaces S S).symm ⟨S.obj * S.obj, by rw [idem S.alg, idem S.alg],
    by rw [idem S.alg, idem S.alg]⟩

/-- Multiplication is invertible in the category of bimodules.
The inverse is the bimodule section of multiplication. -/
def multiplicationIso : S.square ≅ S.diagonalInterface :=
  eqToIso (Interface.ext (idem S.alg))

/-- The forward arrow really is the multiplication of the Gray algebra. -/
theorem multiplicationIso_hom :
    (Interface.maps _ _ S.multiplicationIso.hom).hom = S.alg.mul :=
  Subsingleton.elim _ _

/-- The section with its two action comparisons. -/
def comultiplication : Interface.Map S.diagonalInterface S.square :=
  Interface.maps _ _ S.multiplicationIso.inv

/-- The section is a right adjoint of multiplication and the counit is
invertible. The two 1-cells carry their bimodule structure by
`multiplicationIso` and `comultiplication`. -/
def multiplicationEquivalence :
    Bicategory.Equivalence ((gray P).obj ⟨S.obj⟩ ⟨S.obj⟩) (LocallyDiscrete.mk S.obj) :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (f := S.alg.mul)
    (g := S.comultiplication.hom) (eqToIso (Subsingleton.elim _ _))
    (eqToIso (Subsingleton.elim _ _))

/-- The counit admits a section, the inverse counit. -/
theorem multiplication_counit_split :
    S.multiplicationEquivalence.counit.inv ≫ S.multiplicationEquivalence.counit.hom =
      𝟙 (𝟙 (LocallyDiscrete.mk S.obj)) :=
  S.multiplicationEquivalence.counit.inv_hom_id

section Underlying
local instance : MonoidalCategory P := monoidalOfOrder P

/-- The algebra in the underlying monoidal preorder. -/
def mon : Mon P where
  X := S.obj
  mon := {
    one := S.alg.one.as
    mul := S.alg.mul.as
    one_mul := Subsingleton.elim _ _
    mul_one := Subsingleton.elim _ _
    mul_assoc := Subsingleton.elim _ _ }

/-- Ordinary bimodule separability with the same section as above. -/
theorem separable : IsSeparableAlgebraObject S.mon.X :=
  ⟨S.comultiplication.hom.as, ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
    Subsingleton.elim _ _⟩

/-- A coherent Gray right action descends to a right module in the
underlying monoidal category. -/
def underlyingRight (m : S.RightObject) : RightModuleObject S.mon.X m.obj where
  act := m.act.act.as
  unit := Subsingleton.elim _ _
  assoc := Subsingleton.elim _ _

end Underlying
end CatLib.TwoCategory.Gray.Ordered.Alg
