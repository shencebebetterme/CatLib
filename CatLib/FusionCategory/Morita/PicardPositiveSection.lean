/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:55:28 +08:00
-/
module

public import CatLib.FusionCategory.Morita.PicardTransportFunctor
public import CatLib.CategoryTheory.Monoidal.TensorCompatibility

/-! # The positive section normalized on module objects

Choose the identification of the positive section with itself whose
effect on an object acting on a module is the identity. This pins down
the right lineator of the relative product.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardModule
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits FusionCenter
open Functor.LaxLeftLinear Functor.LaxMonoidal CentralTranslationComparison PositiveAction
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] Abelian.hasFiniteBiproducts MonoidalLeftAction.monoidalOppositeLeftAction
  FiniteSemisimpleBimoduleCategory.linearModule
  actionLeft_preservesFiniteColimits ActionEnd.additiveRight
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u z

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type (max z u)} [Category.{u} C] [BraidedFusionCategory k C] (M : PicardModule k C)
    (s : Center.ofBraided C ⋙ M.centralTransport ≅ Center.ofBraided C) [s.hom.IsMonoidal]

local notation "P" => Center.ofBraided C
local notation "B" => M.fusionBimodule
local notation "T" => M.centralTransport
local notation "O" => CenterOpposite.functor C
local instance positiveSectionColimits (X : C) : PreservesFiniteColimits (actionLeft (B).carrier X) := ((B).leftBy X).1
local notation "K" => mapEquivalence M.fusionBimodule.rightActionDual
local notation "J" => DualModuleCategory.centerAction C M.fusionBimodule.carrier k

section
variable {U V : C ⥤ Center C} (e : U ⋙ M.centralTransport ≅ V)

/-- Lift a comparison of two sections along the central transport of a
module to a comparison of their two actions in the center of its dual. -/
def sectionCenterIso : U ⋙ J ≅ (V ⋙ O) ⋙ K :=
  Functor.isoWhiskerLeft U (toCenter B M.translation) ≪≫
    (Functor.associator U (T ⋙ O) K).symm ≪≫
      Functor.isoWhiskerRight ((Functor.associator U T O).symm ≪≫
        Functor.isoWhiskerRight e O) K

instance [U.Monoidal] [V.Monoidal] [e.hom.IsMonoidal] :
    (sectionCenterIso.{u,z} M e).hom.IsMonoidal := by
  simp only [sectionCenterIso, Iso.trans_hom, Iso.symm_hom,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom]
  infer_instance

theorem sectionCenterIso_eval (X : C) (m : (B).carrier) :
    eval B ((sectionCenterIso.{u,z} M e).hom.app X).f m =
      (M.translation.iso (U.obj X) m).hom ≫ (e.hom.app X).f ⊵ₗ m := by
  simp only [sectionCenterIso, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.associator_inv_app, Category.id_comp]
  rfl

end

omit [IsAlgClosed k] [CharZero k] in
private theorem positiveRightTensor (X Y : C) (m : (B).carrier) :
    (αₗ (mop X) (mop Y) m).inv ≫ (μ (P ⋙ O) X Y).f ⊵ₗ m = (αₗ X Y m).inv := by
  let E := mopEquiv C
  let : E.functor.Monoidal := (inferInstance : (sectionRight C).Monoidal)
  let := E.inverseMonoidal
  rw [M.positive_assoc_inv, SectionTransport.inverse_μ, Category.assoc]
  have e : (μ (P ⋙ O) X Y).f.unmop = (β_ X Y).inv := by
    change (μ O ((P).obj X) ((P).obj Y)).f.unmop ≫ 𝟙 _ = _
    rw [CenterOpposite.μ_unmop, Category.comp_id]
    rfl
  change _ ≫ _ ≫ (μ (P ⋙ O) X Y).f.unmop ⊵ₗ m = _
  rw [e, ← comp_actionHomLeft, Iso.hom_inv_id, id_actionHomLeft]
  exact Category.comp_id _

omit [IsAlgClosed k] [CharZero k] [s.hom.IsMonoidal] in
/-- Positive induction detects a morphism from its action on all module objects. -/
theorem positive_ext {X Y : C} {f g : X ⟶ Y} (h : ∀ m : (B).carrier, f ⊵ₗ m = g ⊵ₗ m) :
    f = g := by
  let := M.positiveTest
  apply (DualModuleCategory.positiveInduction k C M.carrier).map_injective
  apply Quiver.Hom.unmop_inj
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  ext m
  exact h m

private def charge (X : C) : X ≅ X :=
  (positive_crossing.{u,z} M X).choose ≪≫ (Center.forget C).mapIso (s.app X)

omit [s.hom.IsMonoidal] in
private theorem charge_eval (X : C) (m : (B).carrier) :
    eval B ((sectionCenterIso.{u,z} M s).hom.app X).f m =
      (charge.{u,z} M s X).hom ⊵ₗ m := by
  rw [sectionCenterIso_eval, (positive_crossing.{u,z} M X).choose_spec, ← comp_actionHomLeft]
  rfl

private theorem charge_tensor (X Y : C) :
    (charge.{u,z} M s (X ⊗ Y)).hom =
      (charge.{u,z} M s X).hom ⊗ₘ (charge.{u,z} M s Y).hom := by
  let t := (sectionCenterIso.{u,z} M s).hom
  have h := NatTrans.IsMonoidal.tensor (τ := t) X Y
  rw [tensorHom_def'] at h
  apply positive_ext.{u,z} M
  intro m
  have q := congrArg (evalCenter B m) h
  change ((αₗ X Y m).inv ≫ (𝟙 (X ⊗ Y)) ⊵ₗ m) ≫ eval B (t.app (X ⊗ Y)).f m =
    (X ⊴ₗ eval B (t.app Y).f m ≫ eval B (t.app X).f (Y ⊙ₗ m)) ≫
      (𝟙 _ ≫ (αₗ (mop X) (mop Y) m).inv) ≫ (μ (P ⋙ O) X Y).f ⊵ₗ m at q
  rw [id_actionHomLeft, Category.comp_id, Category.id_comp, positiveRightTensor.{u,z} M,
    charge_eval,charge_eval,charge_eval] at q
  apply (cancel_epi (αₗ X Y m).inv).mp
  rw [q]
  simpa only [actionHom_def', actionHomRight_id,Category.id_comp] using
    (actionAssocIso_inv_naturality (charge.{u,z} M s X).hom (charge.{u,z} M s Y).hom (𝟙 m))

private def chargeIso : 𝟭 C ≅ 𝟭 C :=
  NatIso.ofComponents (charge.{u,z} M s) (by
    intro X Y f
    apply positive_ext.{u,z} M
    intro m
    rw [comp_actionHomLeft,comp_actionHomLeft]
    erw [← charge_eval.{u,z} M s Y m,← charge_eval.{u,z} M s X m]
    exact congrArg (evalCenter B m) ((sectionCenterIso.{u,z} M s).hom.naturality f))

private instance : (chargeIso.{u,z} M s).hom.IsMonoidal :=
  isMonoidal_of_tensor _ fun X Y => by
    change 𝟙 _ ≫ _ = _ ≫ 𝟙 _
    rw [Category.id_comp,Category.comp_id]
    exact charge_tensor.{u,z} M s X Y

/-- A monoidal comparison on the positive section which cancels the
central translation on each module object. -/
theorem exists_normalizedPositive :
    ∃ p : (P) ⋙ M.centralTransport ≅ (P), p.hom.IsMonoidal ∧
      ∀ X (m : (B).carrier), (M.translation.iso ((P).obj X) m).hom ≫
        (p.hom.app X).f ⊵ₗ m = 𝟙 _ := by
  obtain ⟨t,ht⟩ := (BraidedAutEquivClass.mem_trivialOn k (P) _).mp M.positive
  let a := chargeIso.{u,z} M t
  have : a.hom.IsMonoidal := inferInstanceAs (chargeIso.{u,z} M t).hom.IsMonoidal
  let p := t ≪≫ (P).leftUnitor.symm ≪≫ Functor.isoWhiskerRight a.symm (P) ≪≫ (P).leftUnitor
  refine ⟨p, ?_, ?_⟩
  · simp only [p,Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom]
    infer_instance
  · intro X m
    have e : (p.hom.app X).f = (t.hom.app X).f ≫ a.inv.app X := by
      change (t.hom.app X).f ≫ 𝟙 _ ≫ a.inv.app X ≫ 𝟙 _ = _
      rw [Category.id_comp, Category.comp_id]
    rw [e, comp_actionHomLeft, ← Category.assoc, ← sectionCenterIso_eval.{u,z},
      charge_eval.{u,z}, ← comp_actionHomLeft]
    change (a.hom.app X ≫ a.inv.app X) ⊵ₗ m = _
    rw [a.hom_inv_id_app,id_actionHomLeft]
    rfl

open FiniteSemisimpleBimoduleCategory

/-- The normalized positive trivializations are automatically natural
under every module equivalence. -/
theorem normalizedPositive_natural {M N : PicardModule k C}
    (p : ∀ M : PicardModule k C, P ⋙ M.centralTransport ≅ P)
    (h : ∀ (M : PicardModule k C) X (m : M.fusionBimodule.carrier),
      (M.translation.iso ((P).obj X) m).hom ≫ ((p M).hom.app X).f ⊵ₗ m = 𝟙 _)
    (f : M ⟶ N) (X : C) :
    ((transportFunctor.{u,z} k C).map f).app ((P).obj X) ≫ (p N).hom.app X = (p M).hom.app X := by
  obtain ⟨e,rfl⟩ := ofEquivalence_surjective f
  let L := M.bimoduleEquivalence N e
  let F := L.functor.toFunctor
  let i := M.translation.changeIso N.translation L
  let Z := (P).obj X
  let g := (i.hom.app Z).f ≫ ((p N).hom.app X).f
  let t := reindexTranslation N.translation i
  apply Center.ext
  apply positive_ext.{u,z} M
  intro m
  have hg : (t.iso Z (F.obj m)).hom ≫ g ⊵ₗ F.obj m = 𝟙 _ := by
    unfold g
    rw [comp_actionHomLeft,← Category.assoc]
    exact (congrArg (· ≫ ((p N).hom.app X).f ⊵ₗ F.obj m)
      (reindexTranslation_app N.translation i Z (F.obj m))).trans (h N X _)
  let : F.IsEquivalence := L.toEquivalence.isEquivalence_functor
  change g ⊵ₗ m = ((p M).hom.app X).f ⊵ₗ m
  apply F.map_injective
  apply (cancel_epi (μₗ F X m ≫ F.map (M.translation.iso Z m).hom)).mp
  have w : μₗ F X m ≫ F.map (M.translation.iso Z m).hom =
      (t.iso Z (F.obj m)).hom ≫ μₗ F (M.centralTransport.obj Z).1 m :=
    M.translation.changeIso_preservedBy N.translation L Z m
  rw [Category.assoc _ _ (F.map (((p M).hom.app X).f ⊵ₗ m)), ← F.map_comp, h M X]
  erw [F.map_id,Category.comp_id,w,Category.assoc,← μₗ_naturality_left F g m,
    ← Category.assoc,hg,Category.id_comp]
  rfl

end CatLib.PicardModule
