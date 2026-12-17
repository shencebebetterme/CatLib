/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:14:19 +08:00
-/
module

public import CatLib.TwoCategory.Local.TwoVect.InternalSums
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-! # Transporting splittings of 2-condensation monads

The splitting target may be replaced by an equivalent object. To transport
the retraction, conjugate by the equivalence and use full faithfulness to
lift its two maps. This avoids assuming any strict inverse to the equivalence.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false

namespace Condensation
variable {B : Type*} [Bicategory B] {X Y Z : B}
  (c : Condensation X Y) (u : Bicategory.Equivalence Y Z)

/-- Conjugation from loops on the new target to loops on the original one. -/
def conjugation : (Z ⟶ Z) ⥤ (Y ⟶ Y) :=
  precomp Z u.hom ⋙ postcomp Y u.inv

instance : (conjugation u).IsEquivalence :=
  inferInstanceAs ((precompInvEquivalence (reverse u) Z).trans
    (postcompEquivalence (reverse u) Y)).functor.IsEquivalence

def conjugateUnit : (conjugation u).obj (𝟙 Z) ≅ 𝟙 Y :=
  (ρ_ u.hom) ▷ᵢ u.inv ≪≫ u.unit.symm

def conjugatePair :
    (conjugation u).obj ((u.inv ≫ c.g) ≫ c.f ≫ u.hom) ≅ c.g ≫ c.f :=
  Iso.refl ((u.hom ≫ (u.inv ≫ c.g) ≫ c.f ≫ u.hom) ≫ u.inv) ≪⊗≫
    (u.unit.symm ▷ᵢ (c.g ≫ c.f) ▷ᵢ (u.hom ≫ u.inv)) ≪⊗≫
    ((c.g ≫ c.f) ◁ᵢ u.unit.symm) ≪⊗≫ Iso.refl _

/-- Change the target by lifting the retraction along conjugation. -/
abbrev changeTarget : Condensation X Z where
  f := c.f ≫ u.hom
  g := u.inv ≫ c.g
  retraction := {
    i := (conjugation u).preimage ((conjugateUnit u).hom ≫ c.retraction.i ≫ (c.conjugatePair u).inv)
    r := (conjugation u).preimage ((c.conjugatePair u).hom ≫ c.retraction.r ≫ (conjugateUnit u).inv)
    retract := by
      apply (conjugation u).map_injective
      rw [Functor.map_comp, Functor.map_preimage, Functor.map_preimage, CategoryTheory.Functor.map_id]
      simp [c.retraction.retract_assoc] }

/-- The composite through the new target is the old composite up to the unit. -/
def changeIso : (c.changeTarget u).f ≫ (c.changeTarget u).g ≅ c.f ≫ c.g :=
  Iso.refl ((c.f ≫ u.hom) ≫ u.inv ≫ c.g) ≪⊗≫
    (c.f ◁ᵢ u.unit.symm ▷ᵢ c.g) ≪⊗≫ Iso.refl _

theorem change_r : (u.hom ◁ (c.changeTarget u).retraction.r) ▷ u.inv =
    (c.conjugatePair u).hom ≫ c.retraction.r ≫ (conjugateUnit u).inv :=
  (conjugation u).map_preimage _

theorem change_i : (u.hom ◁ (c.changeTarget u).retraction.i) ▷ u.inv =
    (conjugateUnit u).hom ≫ c.retraction.i ≫ (c.conjugatePair u).inv :=
  (conjugation u).map_preimage _

set_option maxHeartbeats 900000 in
theorem change_mul :
    (c.changeTarget u).mul ≫ (c.changeIso u).hom =
    (c.changeIso u).hom ▷ ((c.changeTarget u).f ≫ (c.changeTarget u).g) ≫
      (c.f ≫ c.g) ◁ (c.changeIso u).hom ≫ c.mul := by
  calc
    _ = 𝟙 (((c.f ≫ u.hom) ≫ u.inv ≫ c.g) ≫ (c.f ≫ u.hom) ≫ u.inv ≫ c.g) ⊗≫
        c.f ◁ ((u.hom ◁ (c.changeTarget u).retraction.r) ▷ u.inv ≫
        (conjugateUnit u).hom) ▷ c.g ⊗≫ 𝟙 _ := by
      unfold mul changeIso conjugateUnit bicategoricalIsoComp
      dsimp only [changeTarget, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
        whiskerRightIso, whiskerLeftIso]
      bicategory
    _ = _ := by
      rw [change_r, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      unfold mul changeIso conjugatePair bicategoricalIsoComp
      dsimp only [changeTarget, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
        whiskerRightIso, whiskerLeftIso]
      bicategory

set_option maxHeartbeats 900000 in
theorem change_comul_inv :
    (c.changeIso u).inv ≫ (c.changeTarget u).comul =
      c.comul ≫ (c.f ≫ c.g) ◁ (c.changeIso u).inv ≫
        (c.changeIso u).inv ▷ ((c.changeTarget u).f ≫ (c.changeTarget u).g) := by
  calc
    _ = 𝟙 (c.f ≫ c.g) ⊗≫
        c.f ◁ ((conjugateUnit u).inv ≫ (u.hom ◁ (c.changeTarget u).retraction.i) ▷ u.inv)
          ▷ c.g ⊗≫ 𝟙 (((c.f ≫ u.hom) ≫ u.inv ≫ c.g) ≫ (c.f ≫ u.hom) ≫ u.inv ≫ c.g) := by
      unfold comul changeIso conjugateUnit bicategoricalIsoComp
      dsimp only [changeTarget, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv,
        whiskerRightIso, whiskerLeftIso]
      bicategory
    _ = _ := by
      rw [change_i, Iso.inv_hom_id_assoc]
      unfold comul changeIso conjugatePair bicategoricalIsoComp
      dsimp only [changeTarget, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv,
        whiskerRightIso, whiskerLeftIso]
      bicategory

theorem change_comul :
    (c.changeTarget u).comul ≫ (c.changeIso u).hom ▷ ((c.changeTarget u).f ≫ (c.changeTarget u).g) ≫
      (c.f ≫ c.g) ◁ (c.changeIso u).hom = (c.changeIso u).hom ≫ c.comul := by
  apply (cancel_epi (c.changeIso u).inv).mp
  rw [← Category.assoc, change_comul_inv, Iso.inv_hom_id_assoc]
  simp only [Category.assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
    id_whiskerRight, Category.id_comp, ← whiskerLeft_comp, whiskerLeft_id, Category.comp_id]

end Condensation

namespace CondensationMonad.Splitting
variable {B : Type*} [Bicategory B] {X Z : B} {e : X ⟶ X} {m : CondensationMonad e}
  (s : m.Splitting)

/-- Replace a splitting target by any equivalent object. The comparison
preserves both the nonunital multiplication and its Frobenius section. -/
def changeTarget (u : Bicategory.Equivalence s.target Z) : m.Splitting where
  target := Z
  condensation := s.condensation.changeTarget u
  iso := s.condensation.changeIso u ≪≫ s.iso
  mul := by
    rw [Iso.trans_hom, ← Category.assoc, Condensation.change_mul, Category.assoc, Category.assoc,
      s.mul, whisker_exchange_assoc, comp_whiskerRight, whiskerLeft_comp, Category.assoc,
      Category.assoc]
  comul := by
    rw [Iso.trans_hom, comp_whiskerRight, whiskerLeft_comp, Category.assoc, ← whisker_exchange_assoc,
      ← Category.assoc ((s.condensation.changeIso u).hom ▷ _), ← Category.assoc,
      ← Category.assoc, Condensation.change_comul, Category.assoc, Category.assoc, s.comul,
      Category.assoc]

end CondensationMonad.Splitting

namespace TwoVect.LocalModule
open MonoidalCategory
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {A : TwoVect.{u,u+1} k} [MonoidalCategory A.carrier] [RigidCategory A.carrier]
  [MonoidalPreadditive A.carrier] [IsMultifusionCategory k A.carrier] [BraidedCategory A.carrier]
  {M : LocalModule A} {E : M ⟶ M} (m : CondensationMonad E)
local instance multifusionForSplitting : MultifusionCategory k A.carrier :=
  MultifusionCategory.ofExisting k _

/-- The full hom categories identify the structure maps and their axioms. -/
def externalMonad : CondensationMonad (show M.external ⟶ M.external from E) :=
  ⟨m.mul, m.comul, m.assoc, m.left_linear, m.right_linear, m.special⟩

/-- Lift an external splitting by internalizing the target object. -/
def internalSplitting (q : (externalMonad m).Splitting) : m.Splitting :=
  let e := externalInternalize (A := A) q.target
  let s := q.changeTarget (reverse e)
  { target := internalize q.target
    condensation := {
      f := s.condensation.f
      g := s.condensation.g
      retraction := s.condensation.retraction }
    iso := s.iso
    mul := s.mul
    comul := s.comul }

omit [CharZero k] [RigidCategory A.carrier] [MonoidalPreadditive A.carrier]
  [IsMultifusionCategory k A.carrier] in
/-- If ordinary modules split all 2-condensation monads, so do internal local modules. -/
theorem condensationComplete (h : IsCondensationComplete (ModCat.{u,u+1} k A.carrier)) :
    IsCondensationComplete (LocalModule A) := by
  intro M E m
  exact (BraidedModCat.condensationComplete h (externalMonad m)).map (internalSplitting m)

/-- In the finite semisimple ordinary case, the outstanding condition for the
local bicategory is finiteness of the module-braiding orbits on each simple base. -/
theorem finiteSemisimple_iff (h : FiniteSemisimple k (ModCat.{u,u+1} k A.carrier)) :
    FiniteSemisimple k (LocalModule A) ↔
      ∀ N : ModCat.{u,u+1} k A.carrier, SimpleObject N → BraidedModCat.FiniteBraidingOrbits N := by
  rw [← BraidedModCat.finiteSimpleObjects_iff h.finiteSimples, ← finiteSimpleObjects_iff]
  refine ⟨fun l => l.finiteSimples, fun fin => ?_⟩
  exact {
    complete := ⟨hasFiniteSums, condensationComplete h.complete.2⟩
    decomposition := hasSimpleDecompositions
    finiteSimples := fin }

end TwoVect.LocalModule

end CatLib.TwoCategory
