/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:13:59 +08:00
-/
import CatLib.TwoCategory.Gray.External.Transformation
import CatLib.TwoCategory.Gray.Ordered

/-! Tests of strict external module 2-categories and equivariant pseudofunctors. -/

namespace CatLib.TwoCategory.Gray.External
open CategoryTheory Bicategory

section
variable {A B M : Type*} [Bicategory A] [Strict A] [Bicategory B] [Strict B]
    [Bicategory M] [Strict M] {G : MonoidStructure A} {H : MonoidStructure B}

example (P : Bimodule G H M) (a : A) (x : M) (b : B) :
    P.right.act.obj (P.left.act.obj (a,x),b) = P.left.act.obj (a,P.right.act.obj (x,b)) :=
  (P.multiply b).comm_obj a x

example (L : LeftAction G M) (x : M) : (L.orbit x).functor.obj G.unit = x :=
  L.orbit_unit x

example (G : MonoidStructure A) (a x : A) :
    ((regular G).multiply x).functor.obj a = G.tensor.obj (a,x) := rfl

end

/-- For a preordered monoid right multiplication commutes with every
left translation, without a commutativity hypothesis. -/
example {P : Type*} [Preorder P] [Monoid P] [MulLeftMono P] [MulRightMono P] (a x b : P) :
    (a * x) * b = a * (x * b) :=
  congrArg LocallyDiscrete.as
    (((regular (Ordered.gray P)).multiply ⟨b⟩).comm_obj ⟨a⟩ ⟨x⟩)

#print axioms regularLeft
#print axioms regularRight
#print axioms regular
#print axioms Cubical.fixRight
#print axioms Cubical.fixLeft
#print axioms Linear.id
#print axioms Bimodule.multiply
#print axioms LeftAction.orbit
#print axioms LeftAction.orbit_unit
#print axioms Linear.obj_eq_orbit
#print axioms Transformation.id
#print axioms Modification.id
#print axioms Modification.comp

end CatLib.TwoCategory.Gray.External
