/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:40:56 +08:00
-/
module

public import CatLib.TwoCategory.Local.Ordered.Tensor
public import CatLib.TwoCategory.Local.Gray.Map

/-! # The hom categories of ordered right modules

The hom category of coherent right-module maps and action-compatible
2-cells is equivalent to the discrete category of carrier inequalities.
The comparison uses the action square with its associativity and unit
equations. This also applies to each right action of a two-sided
interface.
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

namespace RightObject
variable (m n : S.RightObject)

/-- An inequality gives a module map with its full coherence. -/
def map (h : m.obj ≤ n.obj) : m.act.Map n.act where
  hom := ⟨homOfLE h⟩
  act := eqToIso (Subsingleton.elim _ _)
  assoc := Iso.ext (Subsingleton.elim _ _)
  unit := Iso.ext (Subsingleton.elim _ _)

theorem map_unique (f g : m.act.Map n.act) : f = g := by
  obtain ⟨u, e, _, _⟩ := f
  obtain ⟨v, d, _, _⟩ := g
  obtain rfl : u = v := Subsingleton.elim _ _
  obtain rfl : e = d := Iso.ext (Subsingleton.elim _ _)
  rfl

/-- Realize the hom of the locally discrete bicategory as genuine
right module 1- and 2-morphisms. -/
def onHom :
    (LocallyDiscrete.mk m ⟶ LocallyDiscrete.mk n) ⥤ m.act.Map n.act where
  obj f := map m n (leOfHom f.as)
  map _ := ⟨eqToHom (Subsingleton.elim _ _), Subsingleton.elim _ _⟩
  map_id _ := Algebra.RightModule.Cell.ext (Subsingleton.elim _ _)
  map_comp _ _ := Algebra.RightModule.Cell.ext (Subsingleton.elim _ _)

instance : (onHom m n).IsEquivalence where
  full := ⟨fun {f g} _ => ⟨eqToHom (Subsingleton.elim f g),
    Algebra.RightModule.Cell.ext (Subsingleton.elim _ _)⟩⟩
  faithful := ⟨fun _ => Subsingleton.elim _ _⟩
  essSurj := ⟨fun f => ⟨⟨homOfLE (leOfHom f.hom.as)⟩, ⟨eqToIso (map_unique m n _ _)⟩⟩⟩

/-- Equivalence of the presented and the internal hom categories. -/
def homEquivalence :
    (LocallyDiscrete.mk m ⟶ LocallyDiscrete.mk n) ≌ m.act.Map n.act :=
  (onHom m n).asEquivalence

end RightObject

namespace Interface.Map
variable {x y : Interface S T} (f : Interface.Map x y)

/-- Compatibility of an interface map with its right algebra includes
the action associativity and unit equations. -/
def toRight : x.right.Map y.right where
  hom := f.hom
  act := f.right
  assoc := Iso.ext (Subsingleton.elim _ _)
  unit := Iso.ext (Subsingleton.elim _ _)

/-- The left comparison is a coherent left module map. -/
def toLeft : x.left.Hom (Ordered.hom T.alg T.alg le_rfl) y.left :=
  moduleHom _ _ _ (leOfHom f.hom.as)

end Interface.Map

end CatLib.TwoCategory.Gray.Ordered.Alg
