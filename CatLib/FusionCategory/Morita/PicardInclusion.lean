/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:40:57 +08:00
-/
module

public import CatLib.FusionCategory.Morita.PicardPositiveProduct
public import CatLib.FusionCategory.Morita.BrauerPicardGroupoid

/-! # The positive bimodule of a Picard module

A bimodule equivalence comes from the module groupoid precisely when its
comparison of central translations preserves the normalized positive section.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardModule
open CategoryTheory MonoidalCategory FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]

/-- Regard an invertible module as a bimodule by positive induction. -/
def positiveBimodule (M : PicardModule k C) : BrauerPicard k C :=
  ⟨M.fusionBimodule, hasInverse.{u,u+1} M⟩

variable (k C)

/-- The faithful functor to the Brauer–Picard groupoid. -/
def toBrauerPicard : PicardModule k C ⥤ BrauerPicard k C where
  obj := positiveBimodule
  map {M N} f := Quotient.liftOn (show Quotient (arrowSetoid M N) from f)
    (fun e => BrauerPicard.ofEquivalence (M := M.positiveBimodule) (N := N.positiveBimodule)
      (M.bimoduleEquivalence N e))
    (by
      rintro e d ⟨i⟩
      exact (BrauerPicard.ofEquivalence_eq_iff _ _).mpr ⟨(M.positiveLift N).mapIso i⟩)
  map_id M := by
    let S := M.bimoduleEquivalence M (ModuleEquivalence.refl C M.carrier)
    exact Quotient.sound ⟨BimoduleFunctor.isoMk (Iso.refl _) (BimoduleFunctor.Hom.left (𝟙 S.functor))
        (BimoduleFunctor.Hom.right (𝟙 S.functor))⟩
  map_comp {M N L} f g := by
    obtain ⟨e,rfl⟩ := ofEquivalence_surjective f
    obtain ⟨d,rfl⟩ := ofEquivalence_surjective g
    let R := (M.bimoduleEquivalence N e).trans (N.bimoduleEquivalence L d)
    exact Quotient.sound ⟨BimoduleFunctor.isoMk (Iso.refl _) (BimoduleFunctor.Hom.left (𝟙 R.functor))
        (BimoduleFunctor.Hom.right (𝟙 R.functor))⟩

variable {k C} {M N : PicardModule k C}

local notation "F" => toBrauerPicard k C
local notation "P" => Center.ofBraided C
local notation "I" => regularRepresentative k C
/-- A normalized trivialization of positive transport. -/
abbrev positiveNormalization (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type (u+1)) [Category.{u} C] [BraidedFusionCategory k C] :=
  (exists_normalizedPositiveSection.{u,u+1} k C).choose

local notation "℘" => positiveNormalization k C

omit [CharZero k] in
theorem toBrauerPicard_map (e : ModuleEquivalence C M.carrier N.carrier) :
    (F).map (ofEquivalence e) = BrauerPicard.ofEquivalence (M.bimoduleEquivalence N e) := rfl

instance toBrauerPicard_faithful : (F).Faithful where
  map_injective {M N} f g h := by
    obtain ⟨e,rfl⟩ := ofEquivalence_surjective f
    obtain ⟨d,rfl⟩ := ofEquivalence_surjective g
    rw [toBrauerPicard_map, toBrauerPicard_map] at h
    obtain ⟨i⟩ := (BrauerPicard.ofEquivalence_eq_iff _ _).mp h
    exact (ofEquivalence_eq_iff _ _).mpr ⟨(M.positiveLiftFullyFaithful N).preimageIso i⟩

/-- Canonical positive trivialization at an object of the acting category. -/
abbrev positiveIso (M : PicardModule k C) (X : C) :
    M.centralTransport.obj ((P).obj X) ≅ (P).obj X :=
  ((℘).iso M).app X

local instance rightDual (Q : PicardModule k C) : Q.fusionBimodule.rightActionDual.IsEquivalence :=
  (hasInverse.{u,u+1} Q).rightActionDual_isEquivalence

theorem positiveIso_natural (e : ModuleEquivalence C M.carrier N.carrier) (X : C) :
    (M.translation.changeIso N.translation (M.bimoduleEquivalence N e)).hom.app ((P).obj X) ≫
      (N.positiveIso X).hom = (M.positiveIso X).hom := by
  have a := (℘).natural (ofEquivalence e) X
  change _ ≫ N.centralTransport.map ((P).map (𝟙 X)) ≫ (N.positiveIso X).hom = _ at a
  erw [CategoryTheory.Functor.map_id, Category.id_comp] at a
  exact a

/-- Comparing a candidate with its positive lift reduces lifting to an
automorphism fixing the positive section. -/
theorem lift_of_positive
    (J : BimoduleCategoryEquivalence C C M.fusionBimodule.carrier N.fusionBimodule.carrier)
    (h : ∀ X, (M.translation.changeIso N.translation J).hom.app ((P).obj X) ≫
      (N.positiveIso X).hom = (M.positiveIso X).hom) :
    ∃ f : M ⟶ N, (F).map f = BrauerPicard.ofEquivalence J := by
  let e : ModuleEquivalence C M.carrier N.carrier :=
    { toModuleFunctor := J.functor.toModuleFunctor
      isEquivalence := J.toEquivalence.isEquivalence_functor }
  let L := M.bimoduleEquivalence N e
  have h' (X : C) : (centralChange.{u,u+1} M (J.trans L.symm)).hom.app ((P).obj X) = 𝟙 _ := by
    have t := (cancel_mono (N.positiveIso X).hom).mp ((h X).trans (positiveIso_natural e X).symm)
    change (M.translation.changeIso M.translation (J.trans L.symm)).hom.app ((P).obj X) = 𝟙 _
    rw [M.translation.changeIso_trans N.translation M.translation J L.symm,
      CentralTranslationComparison.changeIso_symm, Iso.trans_hom, NatTrans.comp_app, t]
    exact Iso.hom_inv_id_app _ _
  obtain ⟨d, hd⟩ := exists_lift_of_fixed.{u,u+1} M _ h'
  refine ⟨ofEquivalence d ≫ ofEquivalence e, ?_⟩
  rw [Functor.map_comp, toBrauerPicard_map, toBrauerPicard_map,
    ← (BrauerPicard.ofEquivalence_eq_iff _ _).mpr hd]
  erw [BrauerPicard.ofEquivalence_trans (M := M.positiveBimodule) (N := N.positiveBimodule)
    («P» := M.positiveBimodule) J L.symm, BrauerPicard.ofEquivalence_symm
      (M := M.positiveBimodule) (N := N.positiveBimodule) L, Category.assoc,
    IsIso.inv_hom_id, Category.comp_id]

end CatLib.PicardModule
