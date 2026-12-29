/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:00:16 +08:00
-/
module

public import CatLib.FusionCategory.Grading.SectionNaturality
public import CatLib.FusionCategory.Grading.LiftedModels
public import CatLib.FusionCategory.Grading.CrossedLiftChange

/-!
# Normalizing a lifted extension

The choice of a lift on a marked realization differs from the lift
associated to the negative section by a unique monoidal isomorphism.
Incorporating this isomorphism into the boundary identification
recovers the prescribed lift on that very realization.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory BimoduleFunctor CrossedBraiding
open Functor.Monoidal PicardModule FusionGrading PicardMultiplication
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4800
set_option synthInstance.maxSize 4096
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G]
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
    {L D : Discrete G ⥤ BraidedAut k C} [L.Monoidal] [D.Monoidal]

section
variable {B H U : Type*} [Category* B] [Category* H] [Category* U]
    [MonoidalCategory H] [MonoidalCategory U]
    {J : B ⥤ H} {K : B ⥤ U} {I : H ⥤ U} [I.Monoidal]
    {i : J ⋙ I ≅ K} {X Y Z : B} {m : H}
    {s : m ⊗ J.obj X ≅ J.obj Y ⊗ m} {t : I.obj m ⊗ K.obj X ≅ K.obj Y ⊗ I.obj m}
    {s' : m ⊗ J.obj X ≅ J.obj Z ⊗ m} {t' : I.obj m ⊗ K.obj X ≅ K.obj Z ⊗ I.obj m}

theorem PreservesPassage.post (h : PreservesPassage I i s t) (f : Y ⟶ Z)
    (hs : s'.hom = s.hom ≫ J.map f ▷ m) (ht : t'.hom = t.hom ≫ K.map f ▷ I.obj m) :
    PreservesPassage I i s' t' := by
  have v : I.map (J.map f) ≫ i.hom.app Z = i.hom.app Y ≫ K.map f := i.hom.naturality f
  unfold PreservesPassage at *
  rw [hs,ht,mapPair_post,Category.assoc,← comp_whiskerRight,v,comp_whiskerRight,
    ← Category.assoc,h,Category.assoc]

end

namespace FusionGrading.ChargedExtension
variable [CharZero k] [Finite G] {X : ChargedExtension k G C}
    {E : BraidedCrossedExtension k G C} (nd : IsMugerNondegenerate C)
    (i : L ≅ X.positive.action ⋙ (boundaryEquivalence k C nd).functor)
    (j : D ≅ X.positive.action ⋙ (boundaryEquivalence k C nd).functor)
    (hi : X.positive.CompatibleAction nd i X.fixed.2.associator.property.1)
    (hj : X.positive.CompatibleAction nd j X.fixed.2.associator.property.1)
    (η : L ≅ D) (hη : η.hom.IsMonoidal)
local notation "p" g:max => CategoryTheory.Functor.map (BraidedAut.forget k C) (η.hom.app (Discrete.mk g))

omit [Finite G] in
theorem RealizesLift.change {y : LiftComparison E.inclusion L}
    (h : X.RealizesLift (X.positive.sectionTwist nd i _ hi) ⟨E,y⟩)
    (w : η ≪≫ j = i) :
    X.RealizesLift (X.positive.sectionTwist nd j _ hj) ⟨E,y.change η hη⟩ := by
  obtain ⟨r,e,he,d,z⟩ := h
  refine ⟨r,e,he,d,?_⟩
  intro g m hm T
  subst g
  apply (z (m := m) rfl T).post ((p m.degree).app T)
  · exact X.positive.pass_change nd i j η hi hj w X.fixed.2.associator m T
  · exact (E.total.crossing.withMap_comp (r.preserves m) ((y.iso m.degree).hom.app T)
      (E.inclusion.map ((p m.degree).app T))).symm

/-- Every marked realization realizes every compatible lift for a
suitable identification of the action. -/
theorem Realizes.normalize {Y : LiftedExtension D} (h : X.Realizes Y.extension) :
    ∃ i : D ≅ X.positive.action ⋙ (boundaryEquivalence k C nd).functor,
      ∃ hi : X.positive.CompatibleAction nd i X.fixed.2.associator.property.1,
        X.RealizesLift (X.positive.sectionTwist nd i _ hi) Y := by
  let := monoidal k C nd
  let := boundaryMonoidal k C nd
  let := X.positive.actionMonoidal nd X.fixed.2.associator.property.1
  let A := X.positive.action ⋙ (boundaryEquivalence k C nd).functor
  have v : X.positive.CompatibleAction nd (Iso.refl A) X.fixed.2.associator.property.1 :=
    inferInstanceAs (NatTrans.IsMonoidal (𝟙 A))
  obtain ⟨y,r⟩ := h.exists_liftComparison (X.positive.sectionTwist nd (Iso.refl A) _ v)
  obtain ⟨a,ha,t⟩ := y.exists_change Y.lift
  have q : X.positive.CompatibleAction nd a.symm X.fixed.2.associator.property.1 :=
    inferInstanceAs a.inv.IsMonoidal
  refine ⟨a.symm,q,?_⟩
  have b := RealizesLift.change nd (Iso.refl A) a.symm v q a ha r (Iso.self_symm_id a)
  rw [t] at b
  exact b

end FusionGrading.ChargedExtension
end CatLib
