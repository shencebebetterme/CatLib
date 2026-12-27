/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:38:50 +08:00
-/
module

public import CatLib.FusionCategory.Morita.PicardTranslation
public import CatLib.TensorCategory.Center.PicardBimoduleFunctor

/-! # The positive section and changes of a Picard representative

On the positive section a coherent translation is induced by an isomorphism
of acting objects. Hence a change of central transport acts trivially there
exactly when the two lineators agree. This condition passes to products.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardModule

open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction
open Functor.LaxLeftLinear DualModuleCategory FiniteSemisimpleBimoduleCategory
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] monoidalOppositeLeftAction ActionEnd.exactLeft ActionEnd.additiveRight
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u z

variable {k : Type u} [Field k] {C : Type (max z u)} [Category.{u} C]
    [FusionCategory k C] [BraidedCategory C] (M : PicardModule k C)
local notation "P" => Center.ofBraided C
local notation "I" => positiveInduction k C M.carrier
local notation "T" => M.centralTransport

/-- Coherence in the left action and full faithfulness of positive induction
realize a positive crossing by an isomorphism in the acting category. -/
theorem positive_crossing (X : C) :
    ∃ u : X ≅ ((T).obj ((P).obj X)).1, ∀ m : M.fusionBimodule.carrier,
      (M.translation.iso ((P).obj X) m).hom = u.hom ⊵ₗ m := by
  let Z := (P).obj X
  let Y := ((T).obj Z).1
  let A := ((I).obj X).unmop.obj
  let B := ((I).obj Y).unmop.obj
  let e : A.toFunctor ≅ B.toFunctor :=
    NatIso.ofComponents (M.translation.iso Z) (fun f => M.translation.naturality Z f)
  have l : IsModuleNatTrans C e.hom := fun U m =>
    (Iso.inv_comp_eq (centralActionIso Z U m)).mpr (M.translation.left Z U m)
  let i : (I).obj X ≅ (I).obj Y :=
    (ObjectProperty.isoMk _ (ModuleFunctor.isoMk (F := A) (G := B) e l
      (IsModuleNatTrans.inv (C := C) e l))).mop
  let := M.positiveTest
  let u := (I).preimageIso i
  refine ⟨u,fun m => ?_⟩
  have h : (I).map u.hom = i.hom := (I).map_preimage i.hom
  exact (congrArg (fun f => SectionTransport.ev M f m) h).symm

variable [IsAlgClosed k] [CharZero k]
local instance : M.fusionBimodule.rightActionDual.IsEquivalence :=
  (hasInverse.{u,z} M).rightActionDual_isEquivalence
variable (J : BimoduleCategoryEquivalence C C M.fusionBimodule.carrier M.fusionBimodule.carrier)
local notation "F" => J.functor.toFunctor

theorem centralChange_equation (Z : Center C) (m : M.fusionBimodule.carrier) :
    μₗ (F) Z.1 m ≫ (F).map (M.translation.iso Z m).hom ≫
      (F).map (((centralChange.{u,z} M J).hom.app Z).f ⊵ₗ m) =
      (M.translation.iso Z ((F).obj m)).hom ≫ μₗ (F) (mop ((T).obj Z).1) m := by
  let g := ((centralChange.{u,z} M J).hom.app Z).f
  let Y := ((T).obj Z).1
  have h : g ⊵ₗ (F).obj m ≫ μₗ (F) (mop Y) m = μₗ (F) (mop Y) m ≫ (F).map (g ⊵ₗ m) :=
    μₗ_naturality_left (F) g.mop m
  rw [← Category.assoc, centralChange_preserved.{u,z} M J Z m, Category.assoc]
  erw [← h, ← Category.assoc]
  exact congrArg (fun f => f ≫ μₗ (F) (mop Y) m)
    (reindexTranslation_app M.translation (centralChange.{u,z} M J) Z ((F).obj m))

/-- Restricting to a positive central object compares the two lineators at
the very same acting object. -/
theorem centralChange_positive (X : C) (m : M.fusionBimodule.carrier) :
    ∃ u : X ≅ ((T).obj ((P).obj X)).1,
      μₗ (F) X m ≫ (F).map (u.hom ⊵ₗ m) ≫
        (F).map (((centralChange.{u,z} M J).hom.app ((P).obj X)).f ⊵ₗ m) =
      μₗ (F) (mop X) m ≫ (F).map (u.hom ⊵ₗ m) := by
  obtain ⟨u,hu⟩ := positive_crossing.{u,z} M X
  refine ⟨u,?_⟩
  have h := centralChange_equation.{u,z} M J ((P).obj X) m
  rw [hu, hu] at h
  exact h.trans (μₗ_naturality_left (F) u.hom.mop m)

/-- Fixing the positive section is equivalent to having the canonical
positive right lineator. -/
theorem centralChange_fixed_iff (X : C) :
    (centralChange.{u,z} M J).hom.app ((P).obj X) = 𝟙 _ ↔
      ∀ m : M.fusionBimodule.carrier, μₗ (F) X m = μₗ (F) (mop X) m := by
  constructor
  · intro h m
    obtain ⟨u,q⟩ := centralChange_positive.{u,z} M J X m
    rw [h, Center.id_f, id_actionHomLeft, CategoryTheory.Functor.map_id, Category.comp_id] at q
    exact (cancel_mono ((F).map (u.hom ⊵ₗ m))).mp q
  · intro h
    let := M.positiveTest
    apply Center.ext
    rw [Center.id_f]
    apply (I).map_injective
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    let g := ((centralChange.{u,z} M J).hom.app ((P).obj X)).f
    change g ⊵ₗ m = (𝟙 _) ⊵ₗ m
    rw [id_actionHomLeft]
    have hf : (F).IsEquivalence := J.toEquivalence.isEquivalence_functor
    apply (F).map_injective
    rw [CategoryTheory.Functor.map_id]
    obtain ⟨u,q⟩ := centralChange_positive.{u,z} M J X m
    rw [← h] at q
    apply (cancel_epi ((F).map (u.hom ⊵ₗ m))).mp
    rw [Category.comp_id]
    exact (cancel_epi (μₗ (F) X m)).mp q

@[simp] theorem centralChange_lift (e : ModuleEquivalence C M.carrier M.carrier) (X : C) :
    (centralChange.{u,z} M (M.bimoduleEquivalence M e)).hom.app ((P).obj X) = 𝟙 _ :=
  (centralChange_fixed_iff.{u,z} M (M.bimoduleEquivalence M e) X).mpr (fun _ => rfl)

/-- A change fixing all positive objects is isomorphic to the canonical
lift of the underlying left module equivalence. -/
theorem exists_lift_of_fixed
    (h : ∀ X, (centralChange.{u,z} M J).hom.app ((P).obj X) = 𝟙 _) :
    ∃ e : ModuleEquivalence C M.carrier M.carrier,
      Nonempty (J.functor ≅ (M.bimoduleEquivalence M e).functor) := by
  let e : ModuleEquivalence C M.carrier M.carrier :=
    { toModuleFunctor := J.functor.toModuleFunctor
      isEquivalence := J.toEquivalence.isEquivalence_functor }
  refine ⟨e,⟨BimoduleFunctor.isoMk (Iso.refl (F)) ?_ ?_⟩⟩
  · exact BimoduleFunctor.Hom.left (𝟙 J.functor)
  · intro X m
    have q := BimoduleFunctor.Hom.right (𝟙 J.functor) X m
    exact q.trans (congrArg (fun f => (X ⊴ₗ 𝟙 ((F).obj m)) ≫ f)
      ((centralChange_fixed_iff.{u,z} M J X.unmop).mp (h X.unmop) m).symm)

variable (N : PicardModule k C)
local notation "ProdPic" => M.product N

/-- The central change induced by a product of positive lifts is itself
trivial on the positive section. -/
theorem productChange_fixed
    (e : ModuleEquivalence C M.carrier M.carrier)
    (d : ModuleEquivalence C N.carrier N.carrier)
    (K : BimoduleCategoryEquivalence C C
      (ProdPic).fusionBimodule.carrier (ProdPic).fusionBimodule.carrier)
    (h : M.IsProductChange N (M.bimoduleEquivalence M e) (N.bimoduleEquivalence N d) K)
    (X : C) :
    (centralChange.{u,z} (ProdPic) K).hom.app ((P).obj X) = 𝟙 _ := by
  let Z := (P).obj X
  let α := (centralChange.{u,z} N (N.bimoduleEquivalence N d)).hom
  obtain ⟨p,_⟩ := (BraidedAutEquivClass.mem_trivialOn _ _ _).mp M.positive
  have a : α.app ((T).obj Z) = 𝟙 _ := by
    apply (cancel_mono (N.centralTransport.map (p.hom.app X))).mp
    rw [← α.naturality, Category.id_comp]
    exact (congrArg (fun f => _ ≫ f) (centralChange_lift.{u,z} N d X)).trans (Category.comp_id _)
  have w := NatTrans.congr_app ((isProductChange_iff.{u,z} M N _ _ K).mp h) Z
  simp only [NatTrans.comp_app] at w
  apply (cancel_epi ((productComparison.{u,z} M N).hom.app Z)).mp
  rw [Category.comp_id, w]
  simp only [Functor.whiskerRight_app, Functor.whiskerLeft_app,
    centralChange_lift, CategoryTheory.Functor.map_id, Z]
  exact (Category.id_comp (α.app ((T).obj Z) ≫ (productComparison.{u,z} M N).hom.app Z)).trans
    ((congrArg (fun f => f ≫ (productComparison.{u,z} M N).hom.app Z) a).trans (Category.id_comp _))

/-- The relative product of left module automorphisms, with uniqueness up to
a left module isomorphism. The product condition compares the actual
balanced pairings and both outer lineators. -/
theorem exists_productLift
    (e : ModuleEquivalence C M.carrier M.carrier)
    (d : ModuleEquivalence C N.carrier N.carrier) :
    ∃ g : ModuleEquivalence C (ProdPic).carrier (ProdPic).carrier,
      M.IsProductChange N (M.bimoduleEquivalence M e) (N.bimoduleEquivalence N d)
        ((ProdPic).bimoduleEquivalence (ProdPic) g) ∧
      ∀ g', M.IsProductChange N (M.bimoduleEquivalence M e) (N.bimoduleEquivalence N d)
        ((ProdPic).bimoduleEquivalence (ProdPic) g') →
        Nonempty (g.toModuleFunctor ≅ g'.toModuleFunctor) := by
  let A := M.bimoduleEquivalence M e
  let B := N.bimoduleEquivalence N d
  obtain ⟨K,hK,u⟩ := exists_productChange.{u,z} M N A B
  obtain ⟨g,⟨i⟩⟩ := exists_lift_of_fixed.{u,z} (ProdPic) K (productChange_fixed.{u,z} M N e d K hK)
  refine ⟨g,hK.of_iso (Iso.refl _) (Iso.refl _) i,fun g' h' => ?_⟩
  obtain ⟨j⟩ := u _ h'
  exact ⟨((ProdPic).positiveLiftFullyFaithful (ProdPic)).preimageIso (i.symm ≪≫ j)⟩

end CatLib.PicardModule
