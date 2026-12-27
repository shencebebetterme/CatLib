/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:09:27 +08:00
-/
module

public import CatLib.FusionCategory.Morita.PicardPositiveChange
public import CatLib.TensorCategory.Center.PicardGroupoid

/-! # Functoriality of Picard transport on the center

A module equivalence carries the two coherent translations into one another
via its positive bimodule lift. The comparison only depends on the arrow in
the Picard groupoid, since a module isomorphism lifts to both actions.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardModule
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u z

variable (k : Type u) [Field k] (C : Type (max z u)) [Category.{u} C]
    [FusionCategory k C] [BraidedCategory C] [IsAlgClosed k] [CharZero k]

local instance transportRightActionDual (M : PicardModule k C) : M.fusionBimodule.rightActionDual.IsEquivalence :=
  (hasInverse.{u,z} M).rightActionDual_isEquivalence

/-- The action of the Picard groupoid by central transports. -/
def transportFunctor : PicardModule k C ⥤ Center C ⥤ Center C where
  obj M := M.centralTransport
  map {M N} f := Quotient.liftOn (show Quotient (arrowSetoid M N) from f)
    (fun e => (M.translation.changeIso N.translation (M.bimoduleEquivalence N e)).hom)
    (by
      rintro e d ⟨i⟩
      exact congrArg Iso.hom (M.translation.changeIso_of_iso N.translation _ _
        ((M.positiveLift N).mapIso i)))
  map_id M := by
    let S := M.bimoduleEquivalence M (ModuleEquivalence.refl C M.carrier)
    let I := BimoduleCategoryEquivalence.refl C C M.fusionBimodule.carrier
    have h := M.translation.changeIso_of_iso M.translation S I
      (BimoduleFunctor.isoMk (Iso.refl _) (BimoduleFunctor.Hom.left (𝟙 S.functor))
        (BimoduleFunctor.Hom.right (𝟙 S.functor)))
    exact congrArg Iso.hom (h.trans M.translation.changeIso_refl)
  map_comp {M N P} f g := by
    obtain ⟨e,rfl⟩ := ofEquivalence_surjective f
    obtain ⟨d,rfl⟩ := ofEquivalence_surjective g
    let S := M.bimoduleEquivalence N e
    let T := N.bimoduleEquivalence P d
    have h := M.translation.changeIso_of_iso P.translation (M.bimoduleEquivalence P (e.trans d))
      (S.trans T) (BimoduleFunctor.isoMk (Iso.refl _)
        (BimoduleFunctor.Hom.left (𝟙 (S.trans T).functor))
        (BimoduleFunctor.Hom.right (𝟙 (S.trans T).functor)))
    exact congrArg Iso.hom (h.trans (M.translation.changeIso_trans N.translation P.translation S T))

variable {k C} {M N : PicardModule k C}

theorem transportFunctor_map (e : ModuleEquivalence C M.carrier N.carrier) :
    (transportFunctor.{u,z} k C).map (ofEquivalence e) =
      (M.translation.changeIso N.translation (M.bimoduleEquivalence N e)).hom := rfl

theorem transportFunctor_map_aut (e : ModuleEquivalence C M.carrier M.carrier) :
    (transportFunctor.{u,z} k C).map (ofEquivalence e) =
      (centralChange.{u,z} M (M.bimoduleEquivalence M e)).hom := rfl

instance transportFunctor_monoidal (M : PicardModule k C) :
    ((transportFunctor.{u,z} k C).obj M).Monoidal :=
  inferInstanceAs M.centralTransport.Monoidal

instance transportFunctor_isEquivalence (M : PicardModule k C) :
    ((transportFunctor.{u,z} k C).obj M).IsEquivalence :=
  inferInstanceAs M.centralTransport.IsEquivalence

instance transportFunctor_map_monoidal (f : M ⟶ N) :
    ((transportFunctor.{u,z} k C).map f).IsMonoidal := by
  obtain ⟨e,rfl⟩ := ofEquivalence_surjective f
  exact inferInstanceAs (NatTrans.IsMonoidal
    (M.translation.changeIso N.translation (M.bimoduleEquivalence N e)).hom)

end CatLib.PicardModule
