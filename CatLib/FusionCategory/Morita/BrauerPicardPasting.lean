/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:04:51 +08:00
-/
module

public import CatLib.FusionCategory.Morita.BrauerPicardDiagramChange
public import CatLib.TensorCategory.Module.PairChangePasting

/-! # Pasting and inverting comparisons of Brauer–Picard diagrams

The two iterated products of a triangle comparison commute with pasting.
On a composite with the inverse, both iterated products reduce to the
counit of the comparison on the long edge. This gives inverse transport
of tetrahedra for diagrams indexed by any category.
-/

@[expose] public section
noncomputable section
namespace CatLib.BrauerPicard
open CategoryTheory MonoidalCategory CategoricalGroup.Pentagon
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u r t
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {B : Type (u+1)} [Category.{u} B] [FusionCategory k B]
    {I : Type t} [Category.{r} I]

namespace Square
omit [IsAlgClosed k] [CharZero k]
open BalancedBifunctor.PairChange
variable {M N L Q P R : BrauerPicard k B}
    {U : Pairing M N L}
    {V : Pairing L Q P}
    {W : Pairing N Q R}
    {S : Pairing M R P}
variable {M' N' L' Q' P' R' : BrauerPicard k B}
    {U' : Pairing M' N' L'}
    {V' : Pairing L' Q' P'}
    {W' : Pairing N' Q' R'}
    {S' : Pairing M' R' P'}
    {jM : Change M M'}
    {jN : Change N N'}
    {jL : Change L L'}
    {jQ : Change Q Q'}
    {jP : Change P P'}
    {jR : Change R R'}
    (a : Square U U' jM jN jL)
    (b : Square V V' jL jQ jP)
    (c : Square W W' jN jQ jR)
    (d : Square S S' jM jR jP)
variable {M'' N'' L'' Q'' P'' R'' : BrauerPicard k B}
    {U'' : Pairing M'' N'' L''}
    {V'' : Pairing L'' Q'' P''}
    {W'' : Pairing N'' Q'' R''}
    {S'' : Pairing M'' R'' P''}
    {jM' : Change M' M''}
    {jN' : Change N' N''}
    {jL' : Change L' L''}
    {jQ' : Change Q' Q''}
    {jP' : Change P' P''}
    {jR' : Change R' R''}
    (a' : Square U' U'' jM' jN' jL')
    (b' : Square V' V'' jL' jQ' jP')
    (c' : Square W' W'' jN' jQ' jR')
    (d' : Square S' S'' jM' jR' jP')

theorem lhs_trans (X : M.val.carrier) (Y : N.val.carrier) (Z : Q.val.carrier) :
    ((a.trans a').lhsIso (b.trans b') X Y Z).hom =
      jP'.functor.toFunctor.map (a.lhsIso b X Y Z).hom ≫
        (a'.lhsIso b' (jM.functor.toFunctor.obj X) (jN.functor.toFunctor.obj Y)
          (jQ.functor.toFunctor.obj Z)).hom := by
  dsimp only [lhsIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [trans_app, trans_app]
  erw [Functor.map_comp, jP'.functor.toFunctor.map_comp, Category.assoc, Category.assoc,
    b'.first_assoc]
  rfl

theorem rhs_trans (X : M.val.carrier) (Y : N.val.carrier) (Z : Q.val.carrier) :
    ((c.trans c').rhsIso (d.trans d') X Y Z).hom =
      jP'.functor.toFunctor.map (c.rhsIso d X Y Z).hom ≫
        (c'.rhsIso d' (jM.functor.toFunctor.obj X) (jN.functor.toFunctor.obj Y)
          (jQ.functor.toFunctor.obj Z)).hom := by
  dsimp only [rhsIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [trans_app, trans_app]
  erw [Functor.map_comp, jP'.functor.toFunctor.map_comp, Category.assoc, Category.assoc,
    d'.second_assoc]
  rfl

theorem lhs_symm_trans (X : M'.val.carrier) (Y : N'.val.carrier) (Z : Q'.val.carrier) :
    ((a.symm.trans a).lhsIso (b.symm.trans b) X Y Z).hom ≫
      V'.tensor.obj.toFunctor.map (U'.tensor.obj.toFunctor.map
        (jM.counitIso.hom.hom.app X ×ₘ jN.counitIso.hom.hom.app Y) ×ₘ jQ.counitIso.hom.hom.app Z) =
      jP.counitIso.hom.hom.app (V'.tensor.obj.toFunctor.obj (U'.tensor.obj.toFunctor.obj (X,Y),Z)) := by
  dsimp only [lhsIso, Iso.trans_hom, Functor.mapIso_hom]
  erw [Category.assoc, ← V'.tensor.obj.toFunctor.map_comp, ← b.symm_trans_app]
  apply congrArg (_ ≫ ·)
  exact congrArg V'.tensor.obj.toFunctor.map (CategoryTheory.Prod.hom_ext
    (a.symm_trans_app X Y) (Category.id_comp _))

theorem rhs_symm_trans (X : M'.val.carrier) (Y : N'.val.carrier) (Z : Q'.val.carrier) :
    ((c.symm.trans c).rhsIso (d.symm.trans d) X Y Z).hom ≫
      S'.tensor.obj.toFunctor.map (jM.counitIso.hom.hom.app X ×ₘ W'.tensor.obj.toFunctor.map
        (jN.counitIso.hom.hom.app Y ×ₘ jQ.counitIso.hom.hom.app Z)) =
      jP.counitIso.hom.hom.app (S'.tensor.obj.toFunctor.obj (X,W'.tensor.obj.toFunctor.obj (Y,Z))) := by
  dsimp only [rhsIso, Iso.trans_hom, Functor.mapIso_hom]
  erw [Category.assoc, ← S'.tensor.obj.toFunctor.map_comp, ← d.symm_trans_app]
  apply congrArg (_ ≫ ·)
  exact congrArg S'.tensor.obj.toFunctor.map (CategoryTheory.Prod.hom_ext
    (Category.id_comp _) (c.symm_trans_app Y Z))

end Square

namespace Comparison
variable {x y z : (pentagon k B).Diagram I}

/-- Paste actual changes of pairing, before passing to isomorphism classes. -/
def trans {w : DiagramFrame (products k B) I} (a : Comparison w y) (b : Comparison y.toDiagramFrame z) :
    Comparison w z where
  J f := (a.J f).trans (b.J f)
  change p := (a.change p).trans (b.change p)

/-- Reverse a comparison between two given diagrams. -/
def symm (a : Comparison x.toDiagramFrame y) : Comparison y.toDiagramFrame x where
  J f := (a.J f).symm
  change p := (a.change p).symm

variable {i j l n : I} {f : i ⟶ j} {g : j ⟶ l} {h : l ⟶ n}
    {fg : i ⟶ l} {gh : j ⟶ n} {m : i ⟶ n}
    (p : f ≫ g = fg) (q : g ≫ h = gh) (r : fg ≫ h = m) (s : f ≫ gh = m)

private theorem assoc_heq (e : x = y) : HEq (x.assoc p q r s) (y.assoc p q r s) := by
  subst y
  rfl

/-- Compatibility with all four faces of each tetrahedron. -/
def Intertwines (a : Comparison x.toDiagramFrame y) : Prop :=
  ∀ {i j l n : I} {f : i ⟶ j} {g : j ⟶ l} {h : l ⟶ n}
    {fg : i ⟶ l} {gh : j ⟶ n} {m : i ⟶ n}
    (p : f ≫ g = fg) (q : g ≫ h = gh) (r : fg ≫ h = m) (s : f ≫ gh = m)
    (X : (x.obj f).val.carrier) (Y : (x.obj g).val.carrier) (Z : (x.obj h).val.carrier),
    (a.J m).functor.toFunctor.map ((x.assoc p q r s).val.hom.app (X,Y,Z)) ≫
      ((a.change q).rhsIso (a.change s) X Y Z).hom =
      ((a.change p).lhsIso (a.change r) X Y Z).hom ≫
        (y.assoc p q r s).val.hom.app ((a.J f).functor.toFunctor.obj X,
          (a.J g).functor.toFunctor.obj Y,(a.J h).functor.toFunctor.obj Z)

theorem pull_eq_iff (a : Comparison x.toDiagramFrame y) : a.pull = x ↔ a.Intertwines := by
  constructor
  · intro e i j l n f g h fg gh m p q r s X Y Z
    have w : a.pull.assoc p q r s = x.assoc p q r s := eq_of_heq (assoc_heq p q r s e)
    rw [← w]
    exact (a.change p).pull_comm (a.change r) (a.change q) (a.change s)
      (a.J m).toEquivalence.fullyFaithfulFunctor (y.assoc p q r s).val X Y Z
  · intro e
    refine Diagram.ext' (fun _ => rfl) (fun _ => HEq.rfl) ?_
    intro i j l n f g h fg gh m p q r s
    apply heq_of_eq
    apply Subtype.ext
    apply Iso.ext
    apply NatTrans.ext
    funext ⟨X,Y,Z⟩
    apply (a.J m).toEquivalence.fullyFaithfulFunctor.map_injective
    apply (cancel_mono ((a.change q).rhsIso (a.change s) X Y Z).hom).mp
    exact ((a.change p).pull_comm (a.change r) (a.change q) (a.change s)
      (a.J m).toEquivalence.fullyFaithfulFunctor (y.assoc p q r s).val X Y Z).trans
      (e p q r s X Y Z).symm

/-- Pulling back along a pasted comparison agrees with pulling back along
the first comparison if the second already preserves associators. -/
theorem trans_pull {w : DiagramFrame (products k B) I} (a : Comparison w y)
    (b : Comparison y.toDiagramFrame z) (hb : b.pull = y) :
    (a.trans b).pull = a.pull := by
  apply (pull_eq_iff (x := a.pull) (a.trans b)).mpr
  intro i j l n f g h fg gh m p q r s X Y Z
  have ha := (pull_eq_iff (x := a.pull) a).mp rfl p q r s X Y Z
  have e := (pull_eq_iff b).mp hb p q r s ((a.J f).functor.toFunctor.obj X)
    ((a.J g).functor.toFunctor.obj Y) ((a.J h).functor.toFunctor.obj Z)
  erw [Square.lhs_trans (a.change p) (a.change r) (b.change p) (b.change r),
    Square.rhs_trans (a.change q) (a.change s) (b.change q) (b.change s)]
  erw [← (b.J m).functor.toFunctor.map_comp_assoc, ha,
    (b.J m).functor.toFunctor.map_comp, Category.assoc, e]
  exact (Category.assoc _ _ _).symm

/-- The pasting of a reverse comparison and the original one acts
trivially on every tetrahedron, by naturality with the three counits. -/
theorem symm_trans_pull (a : Comparison x.toDiagramFrame y) :
    (a.symm.trans a).pull = y := by
  apply (pull_eq_iff (x := y) (a.symm.trans a)).mpr
  intro i j l n f g h fg gh m p q r s X Y Z
  let t := (y.assoc p q r s).val
  let e := ((a.J f).toEquivalence.counitIso.app X).prod
    (((a.J g).toEquivalence.counitIso.app Y).prod ((a.J h).toEquivalence.counitIso.app Z))
  apply (cancel_mono (((y.comp q).tensor.obj.tripleRight (y.comp s).tensor.obj).mapIso e).hom).mp
  erw [Category.assoc, Square.rhs_symm_trans (a.change q) (a.change s),
    Category.assoc, ← t.hom.naturality e.hom, ← Category.assoc,
    Square.lhs_symm_trans (a.change p) (a.change r)]
  exact (a.J m).toEquivalence.counit_naturality (t.hom.app (X,Y,Z))

theorem symm_pull (a : Comparison x.toDiagramFrame y) (ha : a.pull = x) :
    a.symm.pull = y :=
  (a.symm.trans_pull a ha).symm.trans a.symm_trans_pull

end Comparison
end CatLib.BrauerPicard
