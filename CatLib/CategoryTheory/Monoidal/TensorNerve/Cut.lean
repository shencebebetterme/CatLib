/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 10:05:14 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorNerve.ConsFunctor
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Splitting off the first interval

The resulting comparison from the reconstructed diagram multiplies the
first edge with an initial segment of the remaining diagram.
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

namespace Diagram
variable {X Y : Diagram C I}

/-- Intervalwise isomorphisms suffice to invert a diagram map. -/
def isoOfApp (f : X ⟶ Y) (h : ∀ {i j : I} (a : i ≤ j), IsIso (f.app a)) : X ≅ Y where
  hom := f
  inv := {
    app a := inv (f.app a)
    unit i := by rw [← f.unit i, Category.assoc, IsIso.hom_inv_id, comp_id]
    mul a b := by
      apply (cancel_mono (f.app (a.trans b))).mp
      rw [Category.assoc, IsIso.inv_hom_id, comp_id, Category.assoc, f.mul,
        ← Category.assoc, tensorHom_comp_tensorHom, IsIso.inv_hom_id, IsIso.inv_hom_id,
        id_tensorHom_id, id_comp] }
  hom_inv_id := Hom.ext (by funext _ _ _; apply IsIso.hom_inv_id)
  inv_hom_id := Hom.ext (by funext _ _ _; apply IsIso.inv_hom_id)

end Diagram
open Diagram
variable {n : ℕ}

/-- The first letter. -/
abbrev head (C : Type*) [Category* C] [MonoidalCategory C] (n : ℕ) :=
  interval C (bot_le : (⊥ : Fin (n+2)) ≤ (0 : Fin (n+1)).succ)

/-- The remaining letters. -/
abbrev tail (C : Type*) [Category* C] [MonoidalCategory C] (n : ℕ) :=
  restriction C (Fin.succOrderEmb (n+1)).toOrderHom

/-- Cut a tensor diagram after its first letter. -/
def cut (C : Type*) [Category* C] [MonoidalCategory C] (n : ℕ) :
    Strings C (n+1) ⥤ C × Strings C n := (head C n).prod' (tail C n)

variable (X : Strings C (n+1))

/-- The comparison on intervals after cutting and rejoining. -/
def rejoinApp {i j : Fin (n+2)} (a : i ≤ j) :
    (cons ((head C n).obj X) ((tail C n).obj X)).edge a ≅ X.edge a := by
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact X.unit 0
  · rename_i j
    exact X.mul (bot_le : ⊥ ≤ (0 : Fin (n+1)).succ)
      (Fin.succ_le_succ_iff.mpr (bot_le : ⊥ ≤ j))
  · exact (not_le_of_gt (Fin.succ_pos _) a).elim
  · exact Iso.refl _

theorem rejoinApp_mul {i j k : Fin (n+2)} (a : i ≤ j) (b : j ≤ k) :
    ((cons ((head C n).obj X) ((tail C n).obj X)).mul a b).hom ≫ (rejoinApp X (a.trans b)).hom =
      ((rejoinApp X a).hom ⊗ₘ (rejoinApp X b).hom) ≫ (X.mul a b).hom := by
  cases i using Fin.cases <;> cases j using Fin.cases
  · change (consMul ((head C n).obj X) ((tail C n).obj X) a b).hom ≫ (rejoinApp X b).hom =
      ((X.unit 0).hom ⊗ₘ (rejoinApp X b).hom) ≫ (X.mul a b).hom
    rw [consMul_initial, tensorHom_def', Category.assoc, X.left, leftUnitor_naturality]
    rfl
  · cases k using Fin.cases
    · exact (not_le_of_gt (Fin.succ_pos _) b).elim
    rename_i j k
    let x := (bot_le : ⊥ ≤ (0 : Fin (n+1)).succ)
    let y := (Fin.succ_le_succ_iff.mpr (bot_le : ⊥ ≤ j))
    change ((α_ (X.edge x) (X.edge y) (X.edge b)).hom ≫ X.edge x ◁ (X.mul y b).hom) ≫
        (X.mul x (y.trans b)).hom =
      ((X.mul x y).hom ⊗ₘ 𝟙 (X.edge b)) ≫ (X.mul a b).hom
    rw [Category.assoc, tensorHom_id, X.assoc]
  · exact (not_le_of_gt (Fin.succ_pos _) a).elim
  · cases k using Fin.cases
    · exact (not_le_of_gt (Fin.succ_pos _) b).elim
    change (X.mul a b).hom ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ _
    rw [comp_id, id_tensorHom_id, id_comp]

/-- Rejoining after cutting is naturally isomorphic to the original diagram. -/
def rejoin : (cut C n ⋙ join C n).obj X ≅ X :=
  isoOfApp {
    app a := (rejoinApp X a).hom
    unit i := by
      cases i using Fin.cases
      · exact Category.id_comp _
      · exact Category.comp_id _
    mul := rejoinApp_mul X } (fun a => (rejoinApp X a).isIso_hom)

theorem rejoin_natural {X Y : Strings C (n+1)} (f : X ⟶ Y) :
    (cut C n ⋙ join C n).map f ≫ (rejoin Y).hom = (rejoin X).hom ≫ f := by
  refine Diagram.Hom.ext ?_
  funext i j a
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact (Category.id_comp (Y.unit 0).hom).trans (f.unit 0).symm
  · rename_i j
    exact (f.mul (bot_le : ⊥ ≤ (0 : Fin (n+1)).succ)
      (Fin.succ_le_succ_iff.mpr (bot_le : ⊥ ≤ j))).symm
  · exact (not_le_of_gt (Fin.succ_pos _) a).elim
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The comparison in the other direction inserts the initial unit of the tail. -/
def recut (W : C × Strings C n) : W ≅ (join C n ⋙ cut C n).obj W :=
  Iso.prod ((ρ_ W.1).symm ≪≫ whiskerLeftIso W.1 (W.2.unit 0)) (Iso.refl W.2)

theorem recut_natural {W V : C × Strings C n} (f : W ⟶ V) :
    f ≫ (recut V).hom = (recut W).hom ≫ (join C n ⋙ cut C n).map f := by
  apply Prod.ext
  · change f.1 ≫ (ρ_ V.1).inv ≫ V.1 ◁ (V.2.unit 0).hom =
      ((ρ_ W.1).inv ≫ W.1 ◁ (W.2.unit 0).hom) ≫ (f.1 ⊗ₘ f.2.app (le_refl 0))
    rw [rightUnitor_inv_naturality_assoc, Category.assoc, ← id_tensorHom, ← id_tensorHom,
      ← tensorHom_id, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, comp_id, id_comp, id_comp, f.2.unit]
  · exact (Category.comp_id f.2).trans (Category.id_comp f.2).symm

/-- Tensor diagrams satisfy the Segal equivalence, one letter at a time. -/
def step (C : Type*) [Category* C] [MonoidalCategory C] (n : ℕ) :
    C × Strings C n ≌ Strings C (n+1) :=
  CategoryTheory.Equivalence.mk (join C n) (cut C n)
    (NatIso.ofComponents recut (fun f => recut_natural f))
    (NatIso.ofComponents rejoin (fun f => rejoin_natural f))

end CatLib.TensorNerve
