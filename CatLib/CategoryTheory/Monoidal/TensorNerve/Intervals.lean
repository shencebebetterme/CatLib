/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 10:11:07 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorNerve.PowerAlgebra
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The tuple of successive intervals

The inverse of the Segal equivalence reads each adjacent edge. Consequently
the arguments selected by a monotone map are the consecutive interval
products, including the empty ones when vertices are repeated.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorNerve
open CategoryTheory Category MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {I J K : Type*} [Preorder I] [Preorder J] [Preorder K]

open SimplexCategory Diagram

variable {n : ℕ}

/-- Read the `i`-th letter. -/
abbrev letter (X : Strings C n) (i : Fin n) :=
  X.edge (Fin.castSucc_le_succ i)

/-- On the inverse equivalence, the tuple really consists of the given letters. -/
theorem tuple_entry (X : Strings C n) (i : Fin n) :
    (tuples C n).inverse.obj X i = letter X i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases
    · rfl
    · rename_i i
      exact ih ((tail C n).obj X) i

/-- The tuple supplied to a cochain by an order map. -/
abbrev blocks {I J : SimplexCategory} (f : I ⟶ J) (X : Strings C J.len) :=
  (tuples C I.len).inverse.obj (X.restrict f.toOrderHom)

theorem blocks_entry {I J : SimplexCategory} (f : I ⟶ J) (X : Strings C J.len) (i : Fin I.len) :
    blocks f X i = X.edge (f.toOrderHom.monotone (Fin.castSucc_le_succ i)) :=
  tuple_entry (X.restrict f.toOrderHom) i

variable (F : C ⥤ D) [F.Monoidal]

/-- Compare the product of the letters with the long interval of an arbitrary diagram. -/
def collapse (X : Strings C n) :
    (power F n).obj ((tuples C n).inverse.obj X) ≅ (total F (Fin (n+1))).obj X :=
  (powerIso F n).app _ ≪≫ (total F (Fin (n+1))).mapIso ((tuples C n).counitIso.app X)

/-- Separate the selected block from the two outside intervals. -/
def isolate {I J : SimplexCategory} (f : I ⟶ J) (X : Strings C J.len) :
    (total F (Fin (J.len+1))).obj X ≅
      ((image F X).edge (bot_le : ⊥ ≤ f.toOrderHom ⊥) ⊗
        (power F I.len).obj (blocks f X)) ⊗ (image F X).edge (le_top : f.toOrderHom ⊤ ≤ ⊤) :=
  let a := (bot_le : ⊥ ≤ f.toOrderHom ⊥)
  let b := f.toOrderHom.monotone (bot_le : (⊥ : Fin (I.len+1)) ≤ ⊤)
  let c := (le_top : f.toOrderHom ⊤ ≤ ⊤)
  let Y := image F X
  (Y.mul (a.trans b) c).symm ≪≫
    whiskerRightIso ((Y.mul a b).symm ≪≫
      whiskerLeftIso (Y.edge a) (collapse F (X.restrict f.toOrderHom)).symm) (Y.edge c)

variable (R : Type*) [CommRing R] [Preadditive D] [Linear R D]

/-- Evaluate an ordinary cochain on a general diagram. -/
theorem endPower_symm_app (t : End (power F n)) (X : Strings C n) :
    ((endPower F n R).symm t).asHom.app X =
      (collapse F X).inv ≫ t.asHom.app ((tuples C n).inverse.obj X) ≫ (collapse F X).hom := by
  obtain ⟨a,rfl⟩ := (endPower F n R).surjective t
  rw [AlgEquiv.symm_apply_apply, endPower_app]
  simp only [collapse, Iso.trans_inv, Iso.trans_hom, CategoryTheory.Functor.mapIso_inv,
    CategoryTheory.Functor.mapIso_hom, Iso.app_inv, Iso.app_hom, Category.assoc,
    Iso.inv_hom_id_app_assoc, ← a.asHom.naturality]
  rw [← Category.assoc, ← CategoryTheory.Functor.map_comp,
    Iso.inv_hom_id_app]
  exact ((congrArg (· ≫ a.asHom.app X) ((total F (Fin (n+1))).map_id X)).trans (id_comp _)).symm

theorem act_isolate {I J : SimplexCategory} (f : I ⟶ J) (t : End (power F I.len))
    (X : Strings C J.len) :
    (act f.toOrderHom ((endPower F I.len R).symm t)).asHom.app X =
      (isolate F f X).hom ≫
        ((image F X).edge (bot_le : ⊥ ≤ f.toOrderHom ⊥) ◁ t.asHom.app (blocks f X)) ▷
          (image F X).edge (le_top : f.toOrderHom ⊤ ≤ ⊤) ≫ (isolate F f X).inv := by
  rw [act_app, endPower_symm_app]
  simp only [isolate, extend, prepend, append, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, whiskerLeft_comp, comp_whiskerRight, Category.assoc]

variable [MonoidalPreadditive D] [MonoidalLinear R D]

/-- Davydov §4 in tuple coordinates. The cochain acts on the consecutive blocks,
and both complementary intervals carry the identity. -/
theorem powerAlgebra_apply {I J : SimplexCategory} (f : I ⟶ J) (t : End (power F I.len))
    (W : Fin J.len → C) :
    let X := (tuples C J.len).functor.obj W
    let e := (powerIso F J.len).app W ≪≫ isolate F f X
    ((powerAlgebra F R).map f t : End (power F J.len)).asHom.app W =
      e.hom ≫ ((image F X).edge (bot_le : ⊥ ≤ f.toOrderHom ⊥) ◁ t.asHom.app (blocks f X)) ▷
        (image F X).edge (le_top : f.toOrderHom ⊤ ≤ ⊤) ≫ e.inv := by
  dsimp only
  rw [powerAlgebra_map, endPower_app, act_isolate]
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.app_hom, Iso.app_inv, Category.assoc]

end CatLib.TensorNerve
