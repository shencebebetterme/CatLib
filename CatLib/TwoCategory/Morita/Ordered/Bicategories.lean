/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:17:12 +08:00
-/
module

public import CatLib.TwoCategory.Morita.Ordered.Reconstruction
public import CatLib.TwoCategory.Morita.Ordered.Balanced

/-! # The ordered Morita bicategories

On one side objects are algebras, arrows are bimodules, and composition
is relative product. On the other side objects are reflective right
modules, arrows are equivariant maps, and composition is ordinary
composition. Both have comparisons as 2-morphisms.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray.Ordered
open CategoryTheory
open scoped Bicategory
set_option backward.isDefEq.respectTransparency false
universe u
variable {P : Type u} [PartialOrder P] [Monoid P] [MulLeftMono P] [MulRightMono P]

open RightAction

/-- The objects of the Morita bicategory of an ordered Gray monoid. -/
structure Alg (P : Type u) [PartialOrder P] [Monoid P] [MulLeftMono P] [MulRightMono P] where
  /-- Algebra carrier. -/
  obj : P
  /-- Coherent multiplication and unit. -/
  alg : Gray.Algebra (gray P) ⟨obj⟩

namespace Alg

instance : Quiver (Alg P) where
  Hom S T := Bimodule S.alg T.alg

instance (S T : Alg P) : PartialOrder (S ⟶ T) :=
  inferInstanceAs (PartialOrder (Bimodule S.alg T.alg))

/-- Whiskering uses the monotonicity of both outer actions. -/
instance : Bicategory (Alg P) where
  id S := diagonal S.alg
  comp x y := relative x y
  whiskerLeft x _ _ e := homOfLE (relative_mono (le_refl x) (leOfHom e))
  whiskerRight e y := homOfLE (relative_mono (leOfHom e) (le_refl y))
  associator x y z := eqToIso (relative_assoc x y z)
  leftUnitor x := eqToIso (relative_left x)
  rightUnitor x := eqToIso (relative_right x)
  whiskerLeft_id _ _ := Subsingleton.elim _ _
  whiskerLeft_comp _ _ _ _ _ _ := Subsingleton.elim _ _
  id_whiskerLeft _ := Subsingleton.elim _ _
  comp_whiskerLeft _ _ _ _ _ := Subsingleton.elim _ _
  id_whiskerRight _ _ := Subsingleton.elim _ _
  comp_whiskerRight _ _ _ := Subsingleton.elim _ _
  whiskerRight_id _ := Subsingleton.elim _ _
  whiskerRight_comp _ _ _ := Subsingleton.elim _ _
  whisker_assoc _ _ _ _ _ := Subsingleton.elim _ _
  whisker_exchange _ _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _

end Alg

/-- The reflection condition is independent of a choice of presenting algebra. -/
structure Mod (P : Type u) [PartialOrder P] [Monoid P] [MulLeftMono P] [MulRightMono P] where
  /-- Objects of the external category. -/
  carrier : Type u
  [order : PartialOrder carrier]
  /-- An external action of the ambient monoid. -/
  act : RightAction P carrier
  /-- The inclusion in the regular module has an equivariant reflector. -/
  reflective : Nonempty (Reflection act)

attribute [instance] Mod.order

namespace Mod

instance : Quiver (Mod P) where
  Hom R T := R.act.Maps T.act

instance (R T : Mod P) : PartialOrder (R ⟶ T) :=
  inferInstanceAs (PartialOrder (R.act.Maps T.act))

theorem pointwise {R T : Mod P} {F G : R ⟶ T} (e : F ≤ G) (x : R.carrier) :
    F.val x ≤ G.val x := e x

/-- Whiskering by monotone equivariant maps. -/
instance : Bicategory (Mod P) where
  id R := R.act.identity
  comp F G := thenMap F G
  whiskerLeft F _ _ e := homOfLE (fun x => pointwise (leOfHom e) (F.val x))
  whiskerRight e H := homOfLE (fun x => H.val.monotone (pointwise (leOfHom e) x))
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  whiskerLeft_id _ _ := Subsingleton.elim _ _
  whiskerLeft_comp _ _ _ _ _ _ := Subsingleton.elim _ _
  id_whiskerLeft _ := Subsingleton.elim _ _
  comp_whiskerLeft _ _ _ _ _ := Subsingleton.elim _ _
  id_whiskerRight _ _ := Subsingleton.elim _ _
  comp_whiskerRight _ _ _ := Subsingleton.elim _ _
  whiskerRight_id _ := Subsingleton.elim _ _
  whiskerRight_comp _ _ _ := Subsingleton.elim _ _
  whisker_assoc _ _ _ _ _ := Subsingleton.elim _ _
  whisker_exchange _ _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _

end Mod

/-- The object part of the Morita comparison. -/
def modOf (S : Alg P) : Mod P :=
  { carrier := Module S.alg
    act := modules S.alg
    reflective := ⟨Reflection.ofAlgebra S.alg⟩ }

end CatLib.TwoCategory.Gray.Ordered
