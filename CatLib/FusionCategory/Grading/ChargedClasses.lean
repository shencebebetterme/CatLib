/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:58:02 +08:00
-/
module

public import CatLib.FusionCategory.Grading.ChargedMarking
public import CatLib.FusionCategory.Grading.CentralSquareDescent

/-!
# Classes of charged extensions

A charge is tested on the balanced multiplication before passing to any
sum completion. The homogeneous comparison criterion also supplies the
equivalence relation, with an inverse respecting the degrees of zero objects.
-/

@[expose] public section
noncomputable section
namespace CatLib
open TensorFunctor (factorComposite)
open CategoryTheory MonoidalCategory PicardMultiplication PreservesHalfBraiding
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4800
set_option synthInstance.maxSize 4096
universe u

section
variable {B C D : Type*} [Category* B] [Category* C] [Category* D]
    [MonoidalCategory B] [MonoidalCategory C] [MonoidalCategory D]
    {J : B ⥤ C} [J.Monoidal] {K : B ⥤ D} [K.Monoidal]
    {b : ∀ T, HalfBraiding (J.obj T)} {c : ∀ T, HalfBraiding (K.obj T)}

theorem PreservesHalfBraiding.Over.id (J : B ⥤ C) [J.Monoidal]
    (b : ∀ T, HalfBraiding (J.obj T)) : Over (𝟭 C) J J b b := by
  refine ⟨J.rightUnitor,inferInstance,fun T x => ?_⟩
  change 𝟙 _ ≫ ((b T).β x).hom ≫ 𝟙 _ ≫ x ◁ 𝟙 _ = 𝟙 _ ▷ x ≫ _
  rw [whiskerLeft_id,id_whiskerRight,Category.id_comp,Category.id_comp,Category.id_comp,
    Category.comp_id]
  rfl

theorem PreservesHalfBraiding.Over.inverse (E : C ≌ D) [E.functor.Monoidal]
    (h : Over E.functor J K b c) :
    letI := E.inverseMonoidal
    Over E.inverse K J c b := by
  let := E.inverseMonoidal
  obtain ⟨i,_,w⟩ := h
  apply (Over.comp_right_iff w).mp
  exact (Over.id K c).congr E.counitIso

end

variable {k G : Type u} [Field k] [Group G] [IsAlgClosed k]
    {B : Type (u+1)} [Category.{u} B] [FusionCategory k B]

namespace PicardMultiplication.ProductIso
variable {P Q : PicardMultiplication k G B}
    {a : P.CoherentReassociation} {b : Q.CoherentReassociation}
    (j : P.ProductIso Q) (w : j.Intertwines a.val b.val)

/-- Choose the inverse component by component, including at each tagged zero. -/
def byDegrees : a.pieces ≌ b.pieces := by
  let F := (j.toProductMap.piecesComparison w).equiv
  let R (x : Q.Homogeneous) : a.pieces :=
    (P.tag x.degree).obj ((j.J x.degree).toEquivalence.inverse.obj x.obj)
  let e (x : b.pieces) : F.functor.obj (R x) ≅ x :=
    (Q.tag x.degree).mapIso ((j.J x.degree).toEquivalence.counitIso.app x.obj)
  let i (x : b.pieces) : F.inverse.obj x ≅ R x :=
    F.inverse.mapIso (e x).symm ≪≫ F.unitIso.symm.app (R x)
  exact F.changeInverse (F.inverse.isoCopyObj R i)

end PicardMultiplication.ProductIso

namespace FusionGrading.ChargedExtension
variable [BraidedCategory B] (X Y : ChargedExtension k G B)

abbrev half := X.fixed.2.associator.half X.charge

/-- The componentwise test is equivalent to a central comparison of
the marked homogeneous categories. -/
theorem equivalent_iff :
    X.Equivalent Y ↔
      ∃ p : X.fixed.2.system.Comparison Y.fixed.2.system,
        Over p.equiv.functor X.fixed.2.neutralFunctor Y.fixed.2.neutralFunctor X.half Y.half := by
  constructor
  · rintro ⟨j,w,r⟩
    let i := j.markingIso w
    have : i.hom.IsMonoidal := j.markingIso_monoidal w
    exact ⟨j.toProductMap.piecesComparison w,i.symm,inferInstanceAs i.inv.IsMonoidal,
      (j.preservesCharge_iff X.charge Y.charge w).mp r⟩
  · rintro ⟨p,h⟩
    obtain ⟨j,hj,w,iso,hi⟩ := exists_productMap X.fixed.2.associator Y.fixed.2.associator
      p.equiv.functor p.degree
    obtain ⟨i,hm,t⟩ := h.congr iso
    let q : MarkedMap X.fixed.2.associator Y.fixed.2.associator :=
      { j := j, equiv := hj, w := w, e := i.symm, monoidal := inferInstanceAs i.inv.IsMonoidal }
    exact ⟨q.productIso,q.intertwines,(q.central_iff X.charge Y.charge).mp t⟩

theorem Equivalent.refl (X : ChargedExtension k G B) : X.Equivalent X := by
  apply (X.equivalent_iff X).mpr
  let F := 𝟭 X.fixed.2.associator.pieces
  exact ⟨{ equiv := CategoryTheory.Equivalence.refl
           additive := inferInstanceAs F.Additive
           linear := inferInstanceAs (F.Linear k)
           monoidal := inferInstanceAs F.Monoidal
           degree _ := rfl },
    Over.id X.fixed.2.neutralFunctor X.half⟩

variable {X Y} {Z : ChargedExtension k G B}

theorem Equivalent.symm (h : X.Equivalent Y) : Y.Equivalent X := by
  obtain ⟨j,w,r⟩ := h
  let E := j.byDegrees w
  let p := j.toProductMap.piecesComparison w
  let : E.functor.Monoidal := p.monoidal
  let : E.functor.Additive := p.additive
  let : E.functor.Linear k := p.linear
  let := E.inverseMonoidal
  let q : Y.fixed.2.system.Comparison X.fixed.2.system :=
    { equiv := E.symm
      monoidal := inferInstanceAs E.inverse.Monoidal
      additive := inferInstanceAs E.inverse.Additive
      linear := inferInstanceAs (E.inverse.Linear k)
      degree _ := rfl }
  let i := j.markingIso w
  have : i.hom.IsMonoidal := j.markingIso_monoidal w
  apply (Y.equivalent_iff X).mpr
  exact ⟨q,Over.inverse E ⟨i.symm,inferInstanceAs i.inv.IsMonoidal,
    (j.preservesCharge_iff X.charge Y.charge w).mp r⟩⟩

theorem Equivalent.trans (h : X.Equivalent Y) (d : Y.Equivalent Z) : X.Equivalent Z := by
  obtain ⟨p,i,_,u⟩ := (X.equivalent_iff Y).mp h
  obtain ⟨q,j,_,v⟩ := (Y.equivalent_iff Z).mp d
  let F := p.equiv.functor ⋙ q.equiv.functor
  let t : X.fixed.2.system.Comparison Z.fixed.2.system :=
    { equiv := p.equiv.trans q.equiv
      monoidal := inferInstanceAs F.Monoidal
      additive := inferInstanceAs F.Additive
      linear := inferInstanceAs (F.Linear k)
      degree x := (q.degree _).trans (p.degree x) }
  exact (X.equivalent_iff Z).mpr ⟨t,factorComposite i j,inferInstanceAs (factorComposite i j).hom.IsMonoidal,u.trans v⟩

variable (k G B)

def equivalence : Setoid (ChargedExtension k G B) :=
  ⟨Equivalent,Equivalent.refl,Equivalent.symm,Equivalent.trans⟩

/-- Balanced products with coherent reassociations and positive charges,
up to charge-preserving product equivalence. -/
abbrev Classes := Quotient (equivalence k G B)

variable {k G B} (X Y : ChargedExtension k G B)

abbrev classOf : Classes k G B := Quotient.mk _ X

theorem classOf_eq_iff : X.classOf = Y.classOf ↔ X.Equivalent Y := Quotient.eq

end FusionGrading.ChargedExtension
end CatLib
