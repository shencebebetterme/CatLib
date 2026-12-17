/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:17:56 +08:00
-/
module

public import CatLib.TwoCategory.Morita.Ordered.Balanced
public import CatLib.TwoCategory.Gray.External.Transformation

/-! # Ordered actions as external Gray actions

The ordered models have discrete hom categories and at most one 1-cell
between two objects. Equivariance on objects thus determines the whole
pseudofunctor equation. Inequalities determine pseudonatural
transformations, and every modification between parallel ones is unique.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray.Ordered
open CategoryTheory
open scoped Bicategory Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false
variable {P : Type*} [PartialOrder P] [Monoid P] [MulLeftMono P] [MulRightMono P]
    {X Y Z : Type*} [PartialOrder X] [PartialOrder Y] [PartialOrder Z]

local instance externalThin : Quiver.IsThin (LocallyDiscrete X) := fun _ _ =>
  ⟨fun _ _ => Discrete.ext (Subsingleton.elim _ _)⟩

/-- A pseudofunctor between these locally discrete bicategories induces
a monotone map on objects. -/
def lowerMap (F : LocallyDiscrete X ⥤ᵖ LocallyDiscrete Y) : X →o Y where
  toFun x := (F.obj ⟨x⟩).as
  monotone' {x y} h := leOfHom (F.map (X := ⟨x⟩) (Y := ⟨y⟩) ⟨homOfLE h⟩).as

/-- Every pseudofunctor on these bicategories is the lift of its object map. -/
theorem lift_lower (F : LocallyDiscrete X ⥤ᵖ LocallyDiscrete Y) : liftMap (lowerMap F) = F :=
  pseudofunctor_ext_of_thin (fun _ => rfl)

/-- There is at most one pseudonatural transformation between such functors. -/
theorem strongTrans_ext {F H : LocallyDiscrete X ⥤ᵖ LocallyDiscrete Y}
    (s t : Pseudofunctor.StrongTrans F H) : s = t := by
  obtain ⟨a, b, _, _, _⟩ := s
  obtain ⟨c, d, _, _, _⟩ := t
  obtain rfl : a = c := by funext; exact Subsingleton.elim _ _
  obtain rfl : @b = @d := by funext; exact Iso.ext (Subsingleton.elim _ _)
  rfl

namespace RightAction
variable (R : RightAction P X) (T : RightAction P Y)

/-- Extend the ordered action to a right action of the Gray monoid,
including its unit, associativity and cubical comparisons. -/
def external : External.RightAction (gray P) (LocallyDiscrete X) where
  act := R.action
  cubical := {
    normal := fun _ => ⟨_, rfl⟩
    fst := fun _ _ _ => ⟨_, rfl⟩
    snd := fun _ _ _ => ⟨_, rfl⟩ }
  assoc := pseudofunctor_ext_of_thin fun x =>
    LocallyDiscrete.ext (R.assoc x.1.1.as x.1.2.as x.2.as)
  unit := pseudofunctor_ext_of_thin fun x => LocallyDiscrete.ext (R.unit x.as)

/-- Pseudofunctors `F` satisfying `F(xp) = F(x)p` on all cells and
comparisons, expressed as equality of binary pseudofunctors. -/
abbrev Equivariant :=
  {F : LocallyDiscrete X ⥤ᵖ LocallyDiscrete Y //
    R.external.act.comp F =
      (External.pair
        ((Bicategory.Prod.fst (LocallyDiscrete X) (LocallyDiscrete P)).toPseudofunctor.comp F)
        (Bicategory.Prod.snd (LocallyDiscrete X) (LocallyDiscrete P)).toPseudofunctor).comp
        T.external.act}

/-- Ordered module maps are precisely strictly equivariant pseudofunctors. -/
def mapEquiv : R.Maps T ≃ R.Equivariant T where
  toFun F := ⟨liftMap F.val, pseudofunctor_ext_of_thin fun x =>
    LocallyDiscrete.ext (F.property x.1.as x.2.as)⟩
  invFun F := ⟨lowerMap F.val, fun x p => congrArg
    (fun K : LocallyDiscrete X × LocallyDiscrete P ⥤ᵖ LocallyDiscrete Y =>
      (K.obj (⟨x⟩,⟨p⟩)).as) F.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv F := Subtype.ext (lift_lower F.val)

variable {R T} {U : RightAction P Z}

theorem mapEquiv_identity (R : RightAction P X) :
    (R.mapEquiv R R.identity).val = Pseudofunctor.id (LocallyDiscrete X) :=
  pseudofunctor_ext_of_thin (fun _ => rfl)

theorem mapEquiv_comp (F : R.Maps T) (H : T.Maps U) :
    (R.mapEquiv U (thenMap F H)).val =
      (R.mapEquiv T F).val.comp (T.mapEquiv U H).val :=
  pseudofunctor_ext_of_thin (fun _ => rfl)

/-- Pointwise order classifies actual pseudonatural transformations
between the corresponding module pseudofunctors. -/
def pseudonatEquiv (F H : R.Maps T) :
    (F ≤ H) ≃ Pseudofunctor.StrongTrans (R.mapEquiv T F).val (R.mapEquiv T H).val where
  toFun p := {
    app x := ⟨homOfLE (p x.as)⟩
    naturality _ := eqToIso (Subsingleton.elim _ _)
    naturality_naturality _ := Subsingleton.elim _ _
    naturality_id _ := Subsingleton.elim _ _
    naturality_comp _ _ := Subsingleton.elim _ _ }
  invFun t x := leOfHom (t.app ⟨x⟩).as
  left_inv _ := Subsingleton.elim _ _
  right_inv t := strongTrans_ext _ t

/-- Each transformation respects the right action. Both sides are
1-cells with endpoints identified by the equivariance equations. -/
theorem app_action {F H : R.Maps T}
    (t : Pseudofunctor.StrongTrans (R.mapEquiv T F).val (R.mapEquiv T H).val)
    (x : X) (p : P) :
    t.app ⟨R.act x p⟩ ≫ eqToHom (LocallyDiscrete.ext (H.property x p)) =
      eqToHom (LocallyDiscrete.ext (F.property x p)) ≫
        T.action.map (X := (⟨F.val x⟩,⟨p⟩)) (Y := (⟨H.val x⟩,⟨p⟩))
          (t.app ⟨x⟩,𝟙 (LocallyDiscrete.mk p)) := Subsingleton.elim _ _

/-- The modification space of every parallel pair is contractible. -/
@[instance_reducible] def modificationUnique {F H : R.Equivariant T}
    (s t : Pseudofunctor.StrongTrans F.val H.val) :
    Unique (Pseudofunctor.StrongTrans.Modification s t) where
  default := {
    app _ := eqToHom (Subsingleton.elim _ _)
    naturality _ := Subsingleton.elim _ _ }
  uniq _ := Pseudofunctor.StrongTrans.Modification.ext (by funext; exact Subsingleton.elim _ _)

end RightAction

variable {a b : P} (S : Gray.Algebra (gray P) ⟨a⟩) (T : Gray.Algebra (gray P) ⟨b⟩)

/-- Eilenberg–Watts on the actual equivariant pseudofunctors of the
ordered model. Its inverse sends a bimodule to tensoring with it. -/
def wattsEquivariant : (modules S).Equivariant (modules T) ≃ Bimodule S T :=
  ((modules S).mapEquiv (modules T)).symm.trans (eilenbergWatts S T).toEquiv

/-- A bimodule comparison is equivalently a pseudonatural transformation
between the two corresponding tensor pseudofunctors. -/
def wattsPseudonat (x y : Bimodule S T) :
    (x ≤ y) ≃ Pseudofunctor.StrongTrans ((wattsEquivariant S T).symm x).val
      ((wattsEquivariant S T).symm y).val :=
  let e := (eilenbergWatts S T).symm
  (Equiv.cast (propext (e.le_iff_le (x := x) (y := y)).symm)).trans
    (RightAction.pseudonatEquiv (e x) (e y))

end CatLib.TwoCategory.Gray.Ordered
