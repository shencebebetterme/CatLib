/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:54:40 +08:00
-/
module

public import CatLib.FusionCategory.BraidedQuotientCategory
public import Mathlib.CategoryTheory.Comma.Over.Basic

/-! # Towers of braided quotients

Fix a quotient T of C. Postcomposing T with a quotient of its target
produces a quotient of C under T. The resulting functor is an equivalence.
The proof works with the marked comparison triangles themselves.
-/

@[expose] public section
noncomputable section
namespace CatLib.BraidedQuotient
open CategoryTheory TensorFunctor
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 850000

universe s u v w
variable {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [FusionCategory k C] [BraidedCategory C]

section Representatives
variable {Q T P : BraidedQuotient.{s} k C}

/-- A compatible isomorphism of representatives suffices to identify
the arrows. Its uniqueness follows from dominance. -/
theorem Triangle.hom_eq_of (t p : Triangle Q T) (e : t.U ≅ p.U) [m : e.hom.IsMonoidal]
    (h : ∀ X, e.hom.app (Q.F.obj X) ≫ p.i.hom.app X = t.i.hom.app X) : t.hom = p.hom := by
  refine (t.hom_eq_iff p).mpr ⟨e,⟨inferInstance,NatTrans.ext (funext h)⟩,?_⟩
  rintro j ⟨_,hj⟩
  apply Iso.ext
  apply (Q.dominant.generates (IsMultifusionCategory.semisimple k)).natTrans_ext
  intro X
  apply (cancel_mono (p.i.hom.app X)).mp
  exact (congrArg (fun a => a.app X) hj).trans (h X).symm

@[simp] theorem Triangle.comp_hom_app (t : Triangle Q T) (p : Triangle T P) (X : C) :
    (t.comp p).i.hom.app X = p.U.map (t.i.hom.app X) ≫ p.i.hom.app X := by
  change 𝟙 _ ≫ (_ ≫ _) = _
  rw [Category.id_comp]
  rfl

end Representatives

variable (T : BraidedQuotient.{s} k C)
    {P Q R : BraidedQuotient.{s} k T.D}

/-- The quotient obtained by first applying T, then P. -/
def tower (P : BraidedQuotient.{s} k T.D) : BraidedQuotient.{s} k C := by
  exact {
    D := P.D
    F := T.F ⋙ P.F
    R := P.R ⋙ T.R
    dominant := by
      obtain ⟨pl,pc⟩ := Semisimple.exact_of_semisimple (IsMultifusionCategory.semisimple k) P.F
      exact T.dominant.comp P.dominant
    adj := T.adj.comp P.adj }

/-- The canonical triangle from the first quotient into the tower. -/
def step (P : BraidedQuotient.{s} k T.D) : Triangle T (T.tower P) where
  U := P.F
  i := Iso.refl _
  monoidal := inferInstanceAs (NatTrans.IsMonoidal (𝟙 (T.F ⋙ P.F)))

/-- A comparison after the first step also compares the composite quotients. -/
def extend (t : Triangle P Q) : Triangle (T.tower P) (T.tower Q) where
  U := t.U
  i := Functor.associator T.F P.F t.U ≪≫ Functor.isoWhiskerLeft T.F t.i
  monoidal := by
    simp only [Iso.trans_hom,Functor.isoWhiskerLeft_hom]
    infer_instance

@[simp] theorem extend_hom_app (t : Triangle P Q) (X : C) :
    (T.extend t).i.hom.app X = t.i.hom.app (T.F.obj X) := by
  change 𝟙 _ ≫ _ = _
  rw [Category.id_comp]
  rfl

/-- A comparison of towers in the category under T. -/
def underMap (t : Triangle P Q) :
    Under.mk (T.step P).hom ⟶ Under.mk (T.step Q).hom :=
  Under.homMk (T.extend t).hom (by
    apply ((T.step P).comp (T.extend t)).hom_eq_of (T.step Q) t.i
    intro X
    rw [Triangle.comp_hom_app,extend_hom_app]
    change _ ≫ 𝟙 _ = t.U.map (𝟙 _) ≫ _
    rw [Category.comp_id,t.U.map_id,Category.id_comp])

/-- Comparisons of the composite quotients agree precisely when the
original comparisons agree. The reverse implication uses dominance of T. -/
theorem underMap_eq_iff (t p : Triangle P Q) :
    T.underMap t = T.underMap p ↔ t.hom = p.hom := by
  constructor
  · intro h
    have e : (T.extend t).hom = (T.extend p).hom := congrArg Under.Hom.right h
    obtain ⟨j,⟨mj,hj⟩,_⟩ := ((T.extend t).hom_eq_iff (T.extend p)).mp e
    have h' : Functor.whiskerLeft P.F j.hom ≫ p.i.hom = t.i.hom := by
      apply (T.dominant.generates (IsMultifusionCategory.semisimple k)).natTrans_ext
      intro X
      have eq := congrArg (fun a => a.app X) hj
      rw [NatTrans.comp_app,Functor.whiskerLeft_app,extend_hom_app,extend_hom_app] at eq
      exact eq
    exact t.hom_eq_of p j (fun X => congrArg (fun a => a.app X) h')
  intro h
  obtain ⟨j,⟨mj,hj⟩,_⟩ := (t.hom_eq_iff p).mp h
  apply Under.UnderMorphism.ext
  apply (T.extend t).hom_eq_of (T.extend p) j
  intro X
  rw [extend_hom_app,extend_hom_app]
  exact congrArg (fun a => a.app (T.F.obj X)) hj

/-- Postcomposition realizes a quotient of the target of T as a quotient
under T, retaining the factorization arrow. -/
def underFunctor : BraidedQuotient.{s} k T.D ⥤ Under T where
  obj P := Under.mk (T.step P).hom
  map := Quotient.lift (T.underMap) (fun t p h => (T.underMap_eq_iff t p).mpr (Quotient.sound h))
  map_id P := by
    apply Under.UnderMorphism.ext
    have : (Iso.refl (𝟭 P.D)).hom.IsMonoidal :=
      inferInstanceAs (NatTrans.IsMonoidal (𝟙 (𝟭 P.D)))
    apply (T.extend (Triangle.id P)).hom_eq_of (Triangle.id (T.tower P)) (Iso.refl (𝟭 P.D))
    intro X
    change 𝟙 _ ≫ 𝟙 _ = _
    rw [extend_hom_app,Category.id_comp]
    rfl
  map_comp := by
    intro P Q R f g
    induction f,g using Quotient.inductionOn₂ with
    | _ t p =>
      apply Under.UnderMorphism.ext
      have : (Iso.refl (t.U ⋙ p.U)).hom.IsMonoidal :=
        inferInstanceAs (NatTrans.IsMonoidal (𝟙 (t.U ⋙ p.U)))
      apply (T.extend (t.comp p)).hom_eq_of ((T.extend t).comp (T.extend p)) (Iso.refl (t.U ⋙ p.U))
      intro X
      rw [Triangle.comp_hom_app,extend_hom_app,extend_hom_app,extend_hom_app,Triangle.comp_hom_app]
      exact Category.id_comp _

@[simp] theorem underFunctor_map (t : Triangle P Q) :
    T.underFunctor.map t.hom = T.underMap t := rfl

instance : T.underFunctor.Faithful where
  map_injective := by
    intro P Q f g
    induction f,g using Quotient.inductionOn₂ with
    | _ t p => exact (T.underMap_eq_iff t p).mp

instance : T.underFunctor.Full where
  map_surjective := by
    intro P Q f
    let g : T.tower P ⟶ T.tower Q := f.right
    let t : Triangle (T.tower P) (T.tower Q) := Quotient.out g
    have ht : t.hom = f.right := Quotient.out_eq g
    have comm : ((T.step P).comp t).hom = (T.step Q).hom := by
      change (T.step P).hom ≫ t.hom = (T.step Q).hom
      rw [ht]
      exact Under.w f
    obtain ⟨j,⟨mj,hj⟩,_⟩ := (((T.step P).comp t).hom_eq_iff (T.step Q)).mp comm
    let r : Triangle P Q := { U := t.U, i := j, monoidal := mj }
    refine ⟨r.hom,Under.UnderMorphism.ext ?_⟩
    rw [← ht]
    have : (Iso.refl t.U).hom.IsMonoidal := inferInstanceAs (NatTrans.IsMonoidal (𝟙 t.U))
    apply (T.extend r).hom_eq_of t (Iso.refl t.U)
    intro X
    have e := congrArg (fun a => a.app X) hj
    rw [NatTrans.comp_app,Functor.whiskerLeft_app,Triangle.comp_hom_app] at e
    change j.hom.app (T.F.obj X) ≫ 𝟙 _ = t.U.map (𝟙 _) ≫ t.i.hom.app X at e
    rw [Category.comp_id,t.U.map_id,Category.id_comp] at e
    rw [extend_hom_app]
    exact (Category.id_comp _).trans e.symm

section
variable [IsAlgClosed k] {P Q : BraidedQuotient.{s} k C}

/-- The second quotient specified by a triangle over the source. -/
def Triangle.tail (t : Triangle P Q) : BraidedQuotient.{s} k P.D :=
  ofFunctor (k := k) t.U t.dominant

/-- Comparison of the associated tower with the original target quotient. -/
def Triangle.towerEnd (t : Triangle P Q) : Triangle (P.tower t.tail) Q where
  U := 𝟭 Q.D
  braided := inferInstanceAs (𝟭 Q.D).Braided
  additive := inferInstanceAs (𝟭 Q.D).Additive
  linear := inferInstanceAs ((𝟭 Q.D).Linear k)
  i := (P.F ⋙ t.U).rightUnitor ≪≫ t.i
  monoidal := by
    have m : NatTrans.IsMonoidal ((P.F ⋙ t.U).rightUnitor.hom ≫ t.i.hom) := by infer_instance
    exact m

theorem Triangle.towerEnd_comm (t : Triangle P Q) :
    (P.step t.tail).hom ≫ t.towerEnd.hom = t.hom := by
  apply ((P.step t.tail).comp t.towerEnd).hom_eq_of t t.U.rightUnitor
  intro X
  rw [Triangle.comp_hom_app]
  change 𝟙 _ ≫ t.i.hom.app X = 𝟙 _ ≫ 𝟙 _ ≫ t.i.hom.app X
  simp

/-- The tower of a given triangle is isomorphic to the triangle over P. -/
def Triangle.underIso (t : Triangle P Q) : P.underFunctor.obj t.tail ≅ Under.mk t.hom := by
  let r : Triangle Q (P.tower t.tail) := {
    U := 𝟭 Q.D
    braided := inferInstanceAs (𝟭 Q.D).Braided
    additive := inferInstanceAs (𝟭 Q.D).Additive
    linear := inferInstanceAs ((𝟭 Q.D).Linear k)
    i := Q.F.rightUnitor ≪≫ t.i.symm
    monoidal := inferInstanceAs (NatTrans.IsMonoidal (Q.F.rightUnitor.hom ≫ t.i.inv)) }
  have mm : NatTrans.IsMonoidal (𝟭 Q.D).rightUnitor.hom := by infer_instance
  have hl : t.towerEnd.hom ≫ r.hom = 𝟙 _ := by
    apply (t.towerEnd.comp r).hom_eq_of (Triangle.id (P.tower t.tail)) (𝟭 Q.D).rightUnitor (m := mm)
    intro X
    rw [Triangle.comp_hom_app]
    change 𝟙 _ ≫ 𝟙 _ = (𝟙 _ ≫ t.i.hom.app X) ≫ 𝟙 _ ≫ t.i.inv.app X
    simp
  have hr : r.hom ≫ t.towerEnd.hom = 𝟙 _ := by
    apply (r.comp t.towerEnd).hom_eq_of (Triangle.id Q) (𝟭 Q.D).rightUnitor (m := mm)
    intro X
    rw [Triangle.comp_hom_app]
    change 𝟙 _ ≫ 𝟙 _ = (𝟙 _ ≫ t.i.inv.app X) ≫ 𝟙 _ ≫ t.i.hom.app X
    simp
  exact Under.isoMk ⟨t.towerEnd.hom,r.hom,hl,hr⟩ t.towerEnd_comm

instance : T.underFunctor.EssSurj where
  mem_essImage A := by
    let t : Triangle T A.right := Quotient.out A.hom
    have e : t.hom = A.hom := Quotient.out_eq _
    refine ⟨t.tail,⟨t.underIso ≪≫ ?_⟩⟩
    exact Under.isoMk (Iso.refl _) (by change t.hom ≫ 𝟙 _ = A.hom; rw [Category.comp_id,e])

instance : T.underFunctor.IsEquivalence where

/-- Quotienting the target of T is equivalent to quotienting the source
with a specified triangle from T. -/
def underEquivalence : BraidedQuotient.{s} k T.D ≌ Under T :=
  T.underFunctor.asEquivalence

end

end CatLib.BraidedQuotient
