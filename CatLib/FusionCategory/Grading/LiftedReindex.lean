/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:40:09 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CrossedExtensionReindex
public import CatLib.FusionCategory.Grading.LiftTransport

/-! # Relabelling crossed extensions with a prescribed categorical lift

A group isomorphism transports the neutral marking and its comparison
with the prescribed action. The comparison square is tested pointwise,
so transport detects equivalences as well as preserving them.

This supplies the change of universe for quantum-topology 4934c65,
R1133, copyright 2026 Anthropic PBC, Apache-2.0.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory MonoidalCategory CategoricalGroupAction CrossedBraiding
open BraidedAut
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {G H : Type*} [Group G] [Group H]
    {C : Type*} [Category* C] [BraidedFusionCategory k C]
    {L : Discrete G ⥤ BraidedAut k C} [L.Monoidal]

namespace CrossedBraiding.LiftComparison

variable {D : Type*} [Category* D] [FusionCategory k D]
    [CategoricalGroupAction G D] [TensorGroupAction k G D] {F : C ⥤ D} [F.Monoidal]
local notation "A" g:max => Functor.obj (BraidedAut.action L) (Discrete.mk g)
local notation "M" a:max b:max => actionMul L (Discrete.mk a) (Discrete.mk b)
local notation "T" a:max => act D a

omit [IsAlgClosed k] [FusionCategory k D] [TensorGroupAction k G D] [F.Monoidal] in
private theorem product_congr (x : ∀ g : G, F ⋙ (T g) ≅ (A g) ⋙ F)
    (a b c : G) (p : a*b = c) (X : C) :
    (mulIso D a b ≪≫ eqToIso (congrArg (act D) p)).hom.app (F.obj X) ≫ (x c).hom.app X =
      (T a).map ((x b).hom.app X) ≫ (x a).hom.app ((A b).obj X) ≫
        F.map (((M a b).hom ≫ (BraidedAut.action L).map
          (Discrete.eqToHom (X := Discrete.mk (a*b)) (Y := Discrete.mk c) p)).app X) ↔
    (mulIso D a b).hom.app (F.obj X) ≫ (x (a*b)).hom.app X =
      (T a).map ((x b).hom.app X) ≫ (x a).hom.app ((A b).obj X) ≫
        F.map ((M a b).hom.app X) := by
  subst c
  erw [Subsingleton.elim (Discrete.eqToHom _) (𝟙 _),(BraidedAut.action L).map_id,Category.comp_id]
  simp

local notation "R" f:max => Discrete.monoidalFunctor f ⋙ L

omit [IsAlgClosed k] [FusionCategory k D] [TensorGroupAction k G D] [F.Monoidal] in
theorem restrict_product_iff (x : ∀ g : G, F ⋙ (T g) ≅ (A g) ⋙ F)
    (f : H →* G) (a b : H) (X : C) :
    (letI := restrict f D
     (mulIso D a b).hom.app (F.obj X) ≫ (x (f (a*b))).hom.app X =
       (T a).map ((x (f b)).hom.app X) ≫ (x (f a)).hom.app ((A (f b)).obj X) ≫
         F.map ((actionMul (R f) (Discrete.mk a) (Discrete.mk b)).hom.app X)) ↔
    (mulIso D (f a) (f b)).hom.app (F.obj X) ≫ (x (f a*f b)).hom.app X =
      (T (f a)).map ((x (f b)).hom.app X) ≫ (x (f a)).hom.app ((A (f b)).obj X) ≫
        F.map ((M (f a) (f b)).hom.app X) := by
  have h : (actionMul (R f) (Discrete.mk a) (Discrete.mk b)).hom =
      (M (f a) (f b)).hom ≫ (BraidedAut.action L).map
        (Discrete.eqToHom (X := Discrete.mk (f a*f b)) (Y := Discrete.mk (f (a*b)))
          (f.map_mul a b).symm) :=
    (forget k C).map_comp _ _
  let := restrict f D
  rw [restrict_mulIso f D, h]
  exact product_congr (L := L) x _ _ _ (f.map_mul a b).symm X

/-- Restrict an identification of actions along a homomorphism. -/
def restrictAlong (x : LiftComparison F L) (f : H →* G) :
    letI := restrict f D
    letI := restrictTensor f D k
    LiftComparison F (R f) := by
  letI := restrict f D
  letI := restrictTensor f D k
  exact {
    iso h := x.iso (f h)
    monoidal h := x.monoidal (f h)
    product a b X := (restrict_product_iff (L := L) x.iso f a b X).mpr
      (x.product (f a) (f b) X) }

omit [IsAlgClosed k] in
/-- Every comparison for actions restricted along an isomorphism descends.
The data descend pointwise and the product equation reflects along the
surjective change of labels. -/
theorem restrictAlong_surjective (e : H ≃* G) :
    letI := restrict e.toMonoidHom D
    letI := restrictTensor e.toMonoidHom D k
    Function.Surjective (fun x : LiftComparison F L => x.restrictAlong e.toMonoidHom) := by
  let := restrict e.toMonoidHom D
  let := restrictTensor e.toMonoidHom D k
  intro y
  let w := Equiv.piCongrLeft' (fun g : G => F ⋙ (T g) ≅ (A g) ⋙ F) e.toEquiv.symm
  obtain ⟨x,hx⟩ := w.surjective y.iso
  have d (a : H) : x (e a) = y.iso a := congrFun hx a
  have m (g : G) : (x g).hom.IsMonoidal := by
    obtain ⟨a,rfl⟩ := e.surjective g
    rw [d]
    exact y.monoidal a
  refine ⟨⟨x,m,?_⟩,by cases y; cases hx; rfl⟩
  intro g h X
  obtain ⟨a,rfl⟩ := e.surjective g
  obtain ⟨b,rfl⟩ := e.surjective h
  apply (restrict_product_iff (L := L) x e.toMonoidHom a b X).mp
  change _ ≫ (x (e (a*b))).hom.app X =
    (T a).map ((x (e b)).hom.app X) ≫ (x (e a)).hom.app ((A (e b)).obj X) ≫ _
  rw [d,d,d]
  exact y.product a b X

end CrossedBraiding.LiftComparison

namespace LiftedExtension
variable (X Y : LiftedExtension L) (e : H ≃* G)

/-- Relabel the crossed category and restrict its comparison to the same labels. -/
def reindex : LiftedExtension (Discrete.monoidalFunctor e.toMonoidHom ⋙ L) where
  extension := X.extension.reindex e
  lift := by
    letI := restrict e.toMonoidHom X.extension.total.carrier
    letI := restrictTensor e.toMonoidHom X.extension.total.carrier k
    letI : (X.extension.reindexInclusionIso e).hom.IsMonoidal := inferInstance
    letI : (X.extension.reindexInclusionIso e).symm.hom.IsMonoidal :=
      inferInstanceAs (X.extension.reindexInclusionIso e).inv.IsMonoidal
    exact (X.lift.restrictAlong e.toMonoidHom).changeMarking (X.extension.reindexInclusionIso e).symm

@[simp] theorem reindex_iso (a : H) :
    (X.reindex e).lift.iso a = X.lift.iso (e a) := by
  apply Iso.ext
  ext Z
  change (act X.extension.total.carrier (e a)).map (𝟙 _) ≫
    (X.lift.iso (e a)).hom.app Z ≫ 𝟙 _ = _
  rw [CategoryTheory.Functor.map_id,Category.id_comp,Category.comp_id]

private theorem reindex_monoidal_iff
    (J : X.extension.total.carrier ⥤ Y.extension.total.carrier) [J.Monoidal]
    (i : X.extension.inclusion ⋙ J ≅ Y.extension.inclusion) :
    (let j : (X.extension.reindex e).inclusion ⋙ J ≅ (Y.extension.reindex e).inclusion := i
     j.hom.IsMonoidal) ↔ i.hom.IsMonoidal := by
  let a := X.extension.reindexInclusionIso e
  let b := Y.extension.reindexInclusionIso e
  let : a.hom.IsMonoidal := inferInstanceAs (X.extension.reindexInclusionIso e).hom.IsMonoidal
  let : b.hom.IsMonoidal := inferInstanceAs (Y.extension.reindexInclusionIso e).hom.IsMonoidal
  let j : (X.extension.reindex e).inclusion ⋙ J ≅ (Y.extension.reindex e).inclusion := i
  have ha : Functor.whiskerRight a.hom J = 𝟙 (X.extension.inclusion ⋙ J) := by
    ext U
    exact J.map_id _
  have ha' : Functor.whiskerRight a.inv J = 𝟙 (X.extension.inclusion ⋙ J) := by
    ext U
    exact J.map_id _
  constructor
  · intro h
    let : j.hom.IsMonoidal := h
    have t : Functor.whiskerRight a.inv J ≫ j.hom ≫ b.hom = i.hom := by
      rw [ha',Category.id_comp]
      exact Category.comp_id i.hom
    rw [← t]
    infer_instance
  · intro h
    have t : Functor.whiskerRight a.hom J ≫ i.hom ≫ b.inv = j.hom := by
      erw [ha,Category.id_comp]
      exact Category.comp_id i.hom
    change j.hom.IsMonoidal
    rw [← t]
    infer_instance

/-- A crossed equivalence preserves the marking and its specified lift
exactly when a reindexed equivalence does. -/
theorem isEquivalent_reindex_iff :
    (X.reindex e).IsEquivalent (Y.reindex e) ↔ X.IsEquivalent Y := by
  constructor
  · rintro ⟨J,i,m,p⟩
    let K := CrossedEquivalence.ofReindex
      (B := X.extension.total.crossing) (A := Y.extension.total.crossing) e J
    let : K.equiv.toFunctor.Monoidal := K.monoidal
    refine ⟨K,i,(reindex_monoidal_iff X Y e K.equiv.toFunctor i).mp m,?_⟩
    intro g U
    obtain ⟨a,rfl⟩ := e.surjective g
    have h := p a U
    rw [X.reindex_iso,Y.reindex_iso] at h
    let := restrict e.toMonoidHom X.extension.total.carrier
    let := restrict e.toMonoidHom Y.extension.total.carrier
    erw [extendEquivalence_lineator (C := X.extension.total.carrier)
      (D := Y.extension.total.carrier) e J.equiv a]
    exact h
  · rintro ⟨J,i,m,p⟩
    let : J.equiv.toFunctor.Monoidal := J.monoidal
    refine ⟨J.reindex e,i,(reindex_monoidal_iff X Y e J.equiv.toFunctor i).mpr m,?_⟩
    intro a U
    rw [X.reindex_iso,Y.reindex_iso]
    exact p (e a) U

/-- Every lift comparison on the relabelled category comes from the original category. -/
theorem exists_lift_reindex (E : BraidedCrossedExtension k G C)
    (y : LiftComparison (E.reindex e).inclusion (Discrete.monoidalFunctor e.toMonoidHom ⋙ L)) :
    ∃ x : LiftComparison E.inclusion L, ((LiftedExtension.mk E x).reindex e).lift = y := by
  let := restrict e.toMonoidHom E.total.carrier
  let := restrictTensor e.toMonoidHom E.total.carrier k
  let i := E.reindexInclusionIso e
  let m : i.hom.IsMonoidal := inferInstanceAs (E.reindexInclusionIso e).hom.IsMonoidal
  obtain ⟨x,hx⟩ := LiftComparison.restrictAlong_surjective
    (L := L) (F := E.inclusion) e (y.changeMarking i)
  refine ⟨x,?_⟩
  apply LiftComparison.ext
  intro a
  rw [reindex_iso]
  change x.iso (e a) = y.iso a
  have h := congrArg (fun v => v.iso a) hx
  apply Iso.ext
  ext U
  have q := NatTrans.congr_app (congrArg Iso.hom h) U
  change (x.iso (e a)).hom.app U = (act E.total.carrier (e a)).map (𝟙 _) ≫
    (y.iso a).hom.app U ≫ 𝟙 _ at q
  rw [CategoryTheory.Functor.map_id,Category.id_comp,Category.comp_id] at q
  exact q

variable [Finite H]

/-- The prescribed lift, including its comparison with the neutral marking,
survives reindexing in both directions. -/
theorem exists_reindex (Y : LiftedExtension (Discrete.monoidalFunctor e.toMonoidHom ⋙ L)) :
    ∃ X : LiftedExtension L, (X.reindex e).IsEquivalent Y := by
  obtain ⟨J,i,t⟩ := Y.extension.isEquivalent_reindex_symm e.symm
  obtain ⟨y,h⟩ := LiftComparison.exists_transport (E := Y.extension)
    (E' := (Y.extension.reindex e.symm).reindex e) Y.lift J i
  obtain ⟨x,rfl⟩ := exists_lift_reindex (L := L) e (Y.extension.reindex e.symm) y
  exact ⟨⟨_,x⟩,IsEquivalent.symm ⟨J,i,t,h⟩⟩

variable [Finite G]

@[simp] theorem reindex_classOf_iff :
    (X.reindex e).classOf = (Y.reindex e).classOf ↔ X.classOf = Y.classOf := by
  rw [classOf_eq_iff, classOf_eq_iff, isEquivalent_reindex_iff]

variable (L) in
/-- Relabelling induces a bijection on classes with the prescribed lift. -/
def reindexEquiv : Classes L ≃ Classes (Discrete.monoidalFunctor e.toMonoidHom ⋙ L) :=
  Equiv.ofBijective
    (Quotient.lift (fun X : LiftedExtension L => (X.reindex e).classOf)
      (fun X Y h => (X.reindex_classOf_iff Y e).mpr (Quotient.sound h))) (by
    constructor
    · intro x y
      exact Quotient.inductionOn₂ x y fun X Y => (X.reindex_classOf_iff Y e).mp
    · intro y
      refine Quotient.inductionOn y fun Y => ?_
      obtain ⟨X,h⟩ := exists_reindex (L := L) e Y
      exact ⟨X.classOf,classOf_eq_iff.mpr h⟩)

@[simp] theorem reindexEquiv_apply :
    reindexEquiv L e X.classOf = (X.reindex e).classOf := rfl

@[simp] theorem reindexEquiv_symm_apply :
    (reindexEquiv L e).symm (X.reindex e).classOf = X.classOf :=
  (reindexEquiv L e).symm_apply_apply X.classOf

variable (L) in
omit [Finite G] in
theorem nonempty_reindex_iff :
    Nonempty (LiftedExtension (Discrete.monoidalFunctor e.toMonoidHom ⋙ L)) ↔
      Nonempty (LiftedExtension L) :=
  ⟨fun h => ⟨(exists_reindex (L := L) e h.some).choose⟩,
    fun h => ⟨h.some.reindex e⟩⟩

end LiftedExtension
end CatLib
