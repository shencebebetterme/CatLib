/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:20:32 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.Gauging.DescentIso
public import CatLib.TensorCategory.Crossed.Gauging.Classes
public import CatLib.TensorCategory.Crossed.Gauging.FullyFaithful
public import CatLib.TensorCategory.Crossed.GaugingCorrespondence
public import CatLib.TwoCategory.Biequivalence

/-! # Local equivalences for gauging

Free module comparison reduces the lifting of an arbitrary arrow to
the square for base change. Essential surjectivity at an arbitrary
pair of objects then follows by composing with the two recovery
equivalences. Neither the grading nor the arrow has to be faithful
on the set of simple classes.

See quantum-topology R670 (4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Bicategory TwoCategory
set_option backward.isDefEq.respectTransparency false

namespace TwoCategory
variable {A B : Type*} [Bicategory A] [Bicategory B]

/-- Test local essential surjectivity on equivalent representatives. -/
theorem essSurj_of_representatives (L : A ⥤ᵖ B) {W X Y Z : A} (i : W ⟶ X) (j : Y ⟶ Z)
    (e : Bicategory.Equivalence (L.obj W) (L.obj X)) (he : e.hom = L.map i)
    (d : Bicategory.Equivalence (L.obj Y) (L.obj Z)) (hd : d.hom = L.map j)
    (s : (L.mapFunctor X Y).EssSurj) : (L.mapFunctor W Z).EssSurj where
  mem_essImage f := by
    let U := (precompInvEquivalence e (L.obj Y)).symm.trans
      (postcompEquivalence d (L.obj W))
    obtain ⟨g,⟨v⟩⟩ := s.mem_essImage (U.inverse.obj f)
    refine ⟨(i ≫ g) ≫ j, ⟨L.mapComp _ _ ≪≫ whiskerRightIso (L.mapComp i g) _ ≪≫ ?_⟩⟩
    rw [← he, ← hd]
    exact U.functor.mapIso v ≪≫ U.counitIso.app f

end TwoCategory

namespace Gauging
open EquivariantObject CrossedBraiding

universe v w u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G] [Fintype G]
    [NeZero (Fintype.card G : k)]

/-- Every marked functor between regauged fibers comes from a crossed functor. -/
theorem essSurj_fibers {X Y : Marked.{v,w} k G} (P : X.Reduction) (Q : Y.Reduction) :
    ((gauging k G).mapFunctor P.crossed Q.crossed).EssSurj where
  mem_essImage f := by
    let p := (precompInvEquivalence (Marked.toEquivalence P.regauge) Q.crossed.gauged).symm
    let q := postcompEquivalence (Marked.toEquivalence Q.regauge) X
    let F := q.inverse.obj (p.functor.obj f)
    exact ⟨F.descend P Q, ⟨p.fullyFaithfulFunctor.preimageIso
      ((F.descentIso P Q).symm ≪≫ q.counitIso.app (p.functor.obj f))⟩⟩

/-- Gauging sends a crossed equivalence to an equivalence of marked categories. -/
def Crossed.gaugedEquivalence {X Y : Crossed.{v,w} k G}
    (e : CrossedEquivalence X.crossing Y.crossing) :
    Bicategory.Equivalence X.gauged Y.gauged :=
  TwoCategory.mapEquivalence (gauging k G) (Crossed.toEquivalence e)

theorem Crossed.equivalent_fiber (X : Crossed.{v,w} k G) :
    X.Equivalent X.gauged.reduction.crossed :=
  Crossed.mk_eq_iff.mp (X.isReduction_gauged.unique ⟨X.gauged.reduction, rfl⟩)

instance gauging_essSurj (X Y : Crossed.{v,w} k G) :
    ((gauging k G).mapFunctor X Y).EssSurj := by
  obtain ⟨i⟩ := X.equivalent_fiber
  obtain ⟨j⟩ := Y.equivalent_fiber
  exact essSurj_of_representatives (gauging k G) (X := X.gauged.reduction.crossed)
    (Y := Y.gauged.reduction.crossed) i.toCrossedFunctor j.symm.toCrossedFunctor
    (Crossed.gaugedEquivalence i) rfl (Crossed.gaugedEquivalence j.symm) rfl
    (essSurj_fibers X.gauged.reduction Y.gauged.reduction)

instance gauging_localEquivalence (X Y : Crossed.{v,w} k G) :
    ((gauging k G).mapFunctor X Y).IsEquivalence := {}

/-- The marked comparison equivalence at a chosen reduction. -/
def Marked.regauging (Y : Marked.{v,w} k G) :
    Bicategory.Equivalence Y.reduction.crossed.gauged Y :=
  reverse (Marked.toEquivalence Y.reduction.regauge)

instance gauging_biequivalence : IsBiequivalence (gauging.{v,w} k G) where
  onHom _ _ := inferInstance
  onObjects Y := ⟨Y.reduction.crossed, ⟨Y.regauging⟩⟩

end Gauging
end CatLib
