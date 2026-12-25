/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:34:02 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorNerve.Tuples
public import CatLib.CategoryTheory.Monoidal.TensorNerve.Image
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Monoidal comparison on a diagram with a new first letter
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

open Diagram Functor.Monoidal Functor.LaxMonoidal
variable {n : ℕ} (F : C ⥤ D) [F.Monoidal] (U : C) (X : Strings C n)

/-- Only intervals beginning at zero require a structural isomorphism. -/
def mapConsApp {i j : Fin (n+2)} (a : i ≤ j) :
    (cons (F.obj U) (image F X)).edge a ≅ (image F (cons U X)).edge a := by
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact εIso F
  · rename_i j
    exact μIso F U (X.edge (bot_le : ⊥ ≤ j))
  · exact (not_le_of_gt (Fin.succ_pos _) a).elim
  · exact Iso.refl _

theorem mapCons_mul {i j k : Fin (n+2)} (a : i ≤ j) (b : j ≤ k) :
    ((cons (F.obj U) (image F X)).mul a b).hom ≫ (mapConsApp F U X (a.trans b)).hom =
      ((mapConsApp F U X a).hom ⊗ₘ (mapConsApp F U X b).hom) ≫
        ((image F (cons U X)).mul a b).hom := by
  cases i using Fin.cases <;> cases j using Fin.cases
  · change (consMul (F.obj U) (image F X) a b).hom ≫ (mapConsApp F U X b).hom =
      (ε F ⊗ₘ (mapConsApp F U X b).hom) ≫
        μ F (𝟙_ C) (consEdge U X b) ≫ F.map (consMul U X a b).hom
    erw [consMul_initial, consMul_initial, tensorHom_def', Category.assoc, ← left_unitality,
      leftUnitor_naturality]
    rfl
  · cases k using Fin.cases
    · exact (not_le_of_gt (Fin.succ_pos _) b).elim
    rename_i j k
    let x := (bot_le : (⊥ : Fin (n+1)) ≤ j)
    let y := Fin.succ_le_succ_iff.mp b
    change ((α_ (F.obj U) (F.obj (X.edge x)) (F.obj (X.edge y))).hom ≫
        F.obj U ◁ (μ F _ _ ≫ F.map (X.mul x y).hom)) ≫ μ F U (X.edge (x.trans y)) =
      (μ F U (X.edge x) ⊗ₘ 𝟙 (F.obj (X.edge y))) ≫ μ F (U ⊗ X.edge x) (X.edge y) ≫
        F.map ((α_ U _ _).hom ≫ U ◁ (X.mul x y).hom)
    rw [tensorHom_id, whiskerLeft_comp, Category.assoc, Category.assoc, μ_natural_right,
      F.map_comp, associativity_assoc]
  · exact (not_le_of_gt (Fin.succ_pos _) a).elim
  · cases k using Fin.cases
    · exact (not_le_of_gt (Fin.succ_pos _) b).elim
    change _ ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ _
    rw [comp_id, id_tensorHom_id, id_comp]
    rfl

/-- Appending a head commutes with any strong monoidal functor. -/
def mapCons : cons (F.obj U) (image F X) ≅ image F (cons U X) :=
  isoOfApp {
    app a := (mapConsApp F U X a).hom
    unit i := by
      cases i using Fin.cases
      · change 𝟙 _ ≫ ε F = ε F ≫ F.map (𝟙 _)
        rw [id_comp, F.map_id, comp_id]
      · exact comp_id _
    mul := mapCons_mul F U X } (fun a => (mapConsApp F U X a).isIso_hom)

theorem mapCons_inv :
    (mapCons F U X).inv.app (bot_le : ⊥ ≤ ⊤) =
      Functor.OplaxMonoidal.δ F U (X.edge (bot_le : ⊥ ≤ ⊤)) := by
  apply (cancel_epi (μ F U (X.edge (bot_le : ⊥ ≤ ⊤)))).mp
  rw [μ_δ]
  exact congrArg (fun f => Diagram.Hom.app f (bot_le : ⊥ ≤ ⊤)) (mapCons F U X).hom_inv_id

end CatLib.TensorNerve
