/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:48:00 +08:00
-/
module

public import CatLib.TwoCategory.Local.TwoVect.Holonomy
public import CatLib.TwoCategory.Local.TwoVect.Regular
public import CatLib.TwoCategory.TwoVect.Bimodule.Regular

/-! # Examples of holonomies in 2Vect

The regular local module uses the multiplication 1-cell and has double
braiding on pure tensors. For a general action, the identity 2-cell is
a holonomy precisely when the action kills every double braiding.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect
open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
universe u

section
variable {C M : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    [Category* M] [MonoidalLeftAction C M]

open ActionIso

private theorem cross_eq_iff (X Y : C) (m : M) :
    cross X Y m = (cross Y X m).symm ↔
      (doubleBraiding X Y).hom ⊵ₗ m = 𝟙 ((X ⊗ Y) ⊙ₗ m) := by
  change cross X Y m = (cross Y X m).symm ↔
    (actionRight C m).map ((β_ X Y).hom ≫ (β_ Y X).hom) = 𝟙 _
  rw [Functor.map_comp]
  change _ ↔ (cross X Y m).hom ≫ (cross Y X m).hom = 𝟙 _
  constructor
  · intro e
    rw [e]
    exact Iso.inv_hom_id _
  · intro e
    exact Iso.ext ((cancel_mono (cross Y X m).hom).mp (e.trans (cross Y X m).inv_hom_id.symm))

/-- The action need not be faithful. Only the images of the two
crossings must cancel for the trivial holonomy to exist. -/
theorem trivial_iff (C M : Type*) [Category* C] [MonoidalCategory C] [BraidedCategory C]
    [Category* M] [MonoidalLeftAction C M] :
    BraidingLaws (C := C) (M := M) (Iso.refl _) ↔
      ∀ (X Y : C) (m : M), (doubleBraiding X Y).hom ⊵ₗ m = 𝟙 ((X ⊗ Y) ⊙ₗ m) := by
  constructor
  · intro h X Y m
    apply (cross_eq_iff X Y m).mp
    have e := congrArg Iso.hom (h.tensor X Y m)
    change 𝟙 _ ≫ (cross X Y m).hom ≫ (αₗ Y X m).hom =
      (cross Y X m).inv ≫ (αₗ Y X m).hom ≫ Y ⊴ₗ (𝟙 (X ⊙ₗ m)) ≫ 𝟙 _ at e
    rw [actionHomRight_id, Category.id_comp, Category.id_comp, Category.comp_id] at e
    exact Iso.ext ((cancel_mono (αₗ Y X m).hom).mp e)
  · intro h
    refine ⟨fun _ => rfl, fun X Y m => ?_, fun X Y m => ?_⟩
    · apply Iso.ext
      change 𝟙 _ ≫ (αₗ X Y m).inv ≫ (cross Y X m).inv ≫ (αₗ Y X m).hom =
        (αₗ X Y m).inv ≫ (cross X Y m).hom ≫ (αₗ Y X m).hom ≫ Y ⊴ₗ (𝟙 (X ⊙ₗ m))
      rw [actionHomRight_id, Category.comp_id, Category.id_comp, (cross_eq_iff X Y m).mpr (h X Y m)]
      rfl
    · apply Iso.ext
      change 𝟙 _ ≫ (cross X Y m).hom ≫ (αₗ Y X m).hom =
        (cross Y X m).inv ≫ (αₗ Y X m).hom ≫ Y ⊴ₗ (𝟙 (X ⊙ₗ m)) ≫ 𝟙 _
      rw [actionHomRight_id, Category.id_comp, Category.id_comp, Category.comp_id,
        (cross_eq_iff X Y m).mpr (h X Y m)]
      rfl

end

variable {k : Type u} [Field k] [IsAlgClosed k]

namespace InternalModule
variable {A : TwoVect.{u,u+1} k} [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
    (P : InternalModule A)

omit [BraidedCategory A.carrier] in
theorem automorphism_id : P.automorphismEquiv (Iso.refl P.act) = Iso.refl _ := by
  apply Iso.ext
  apply NatTrans.ext
  funext p
  exact P.automorphism_app _ p.1 p.2

/-- A criterion directly on the global action 2-cell. -/
theorem identity_holonomy_iff :
    (P.automorphismEquiv (Iso.refl P.act)).HolonomyLaws ↔
      ∀ (X Y : A) (m : P.external), (doubleBraiding X Y).hom ⊵ₗ m = 𝟙 ((X ⊗ Y) ⊙ₗ m) := by
  rw [ActionIso.laws_iff, P.automorphism_id]
  exact trivial_iff _ _

end InternalModule

/-- Every module over a symmetric algebra has a distinguished local structure. -/
def LocalModule.ofSymmetric {A : TwoVect.{u,u+1} k} [MonoidalCategory A.carrier]
    [SymmetricCategory A.carrier] (P : InternalModule A) : LocalModule A :=
  ⟨P, Iso.refl P.act, P.identity_holonomy_iff.mpr (fun X Y m => by
    rw [centralizes_of_symmetric X Y, id_actionHomLeft])⟩

namespace AlgebraObject

section
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    [L : MonoidalLeftAction C C]

/-- Change the presentation of the regular action along its equality
with the action of the multiplication 1-cell on pairs. -/
def regularOfEq (h : L = selfLeftAction C) : ModuleBraiding C C := by
  subst L
  exact BraidedModCat.regularBraiding C

theorem regularOfEq_app (h : L = selfLeftAction C) (X Y : C) :
    HEq ((regularOfEq h).val.hom.app (X,Y)) (doubleBraiding X Y).hom := by
  subst L
  rfl

end

variable (R : AlgebraObject k) (b : R.Braiding)
set_option maxHeartbeats 600000

/-- Multiplication itself is the action of the regular local module. -/
def regularLocal : R.LocalModules b := by
  letI := R.braidingEquiv b
  let P : InternalModule R.toMonoidal.base := R.algebra.regularLeft
  let h := R.algebra.regularLeft_action
  exact ⟨P, P.holonomyEquiv.symm (regularOfEq (C := R.toMonoidal.base.carrier)
    (L := P.action) h)⟩

theorem regularLocal_act :
    letI := R.braidingEquiv b
    (regularLocal R b).base.act = R.algebra.mul := rfl

/-- On each exterior pair the global regular holonomy is the double
braiding determined by the chosen algebra crossing. -/
theorem regularLocal_app (X Y : R.toMonoidal.base) :
    letI := R.braidingEquiv b
    (regularLocal R b).holonomy.val.hom.hom.app
      ((deligne R.base R.base).tensor.obj.obj (X,Y)) = (doubleBraiding X Y).hom := by
  let _ := R.braidingEquiv b
  let P : InternalModule R.toMonoidal.base := R.algebra.regularLeft
  let h := R.algebra.regularLeft_action
  have e := (regularLocal R b).external_σ X Y
  refine e.symm.trans ?_
  change (P.holonomyEquiv (P.holonomyEquiv.symm
    (regularOfEq (C := R.toMonoidal.base.carrier) (L := P.action) h))).val.hom.app (X,Y) = _
  rw [Equiv.apply_symm_apply]
  exact eq_of_heq (regularOfEq_app (C := R.toMonoidal.base.carrier) (L := P.action) h X Y)

end AlgebraObject

end CatLib.TwoCategory.TwoVect
