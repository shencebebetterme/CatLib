/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 10:04:34 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorNerve.Cons
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Adding a first letter functorially

Arrows in the diagram category are unrestricted on the new letter and
on the tail. Compatibility on all longer intervals follows by naturality.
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

open Diagram
variable {n : ℕ} {U V W : C} {X Y Z : Strings C n} (f : U ⟶ V) (g : X ⟶ Y)

/-- Interval maps induced by a map of letters and a map of diagrams. -/
def consApp {i j : Fin (n+2)} (a : i ≤ j) :
    (cons U X).edge a ⟶ (cons V Y).edge a := by
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact 𝟙 (𝟙_ C)
  · rename_i j
    exact f ⊗ₘ g.app (bot_le : ⊥ ≤ j)
  · exact (not_le_of_gt (Fin.succ_pos _) a).elim
  · exact g.app (Fin.succ_le_succ_iff.mp a)

theorem consApp_mul {i j k : Fin (n+2)} (a : i ≤ j) (b : j ≤ k) :
    ((cons U X).mul a b).hom ≫ consApp f g (a.trans b) =
      (consApp f g a ⊗ₘ consApp f g b) ≫ ((cons V Y).mul a b).hom := by
  cases i using Fin.cases <;> cases j using Fin.cases
  · change (consMul U X a b).hom ≫ _ =
      (𝟙 (𝟙_ C) ⊗ₘ consApp f g b) ≫ (consMul V Y a b).hom
    rw [consMul_initial, consMul_initial, id_tensorHom, leftUnitor_naturality]
    rfl
  · cases k using Fin.cases
    · exact (not_le_of_gt (Fin.succ_pos _) b).elim
    rename_i j k
    let x := (bot_le : (⊥ : Fin (n+1)) ≤ j)
    let y := Fin.succ_le_succ_iff.mp b
    change ((α_ U (X.edge x) (X.edge y)).hom ≫ U ◁ (X.mul x y).hom) ≫
        (f ⊗ₘ g.app (x.trans y)) =
      ((f ⊗ₘ g.app x) ⊗ₘ g.app y) ≫ (α_ V _ _).hom ≫ V ◁ (Y.mul x y).hom
    rw [Category.assoc, associator_naturality_assoc, ← id_tensorHom, ← id_tensorHom,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, id_comp, comp_id, g.mul]
  · exact (not_le_of_gt (Fin.succ_pos _) a).elim
  · cases k using Fin.cases
    · exact (not_le_of_gt (Fin.succ_pos _) b).elim
    exact g.mul _ _

/-- Join a letter map to a diagram morphism. -/
def consMap : cons U X ⟶ cons V Y where
  app := consApp f g
  unit i := by
    cases i using Fin.cases
    · exact Category.id_comp (𝟙 (𝟙_ C))
    · exact g.unit _
  mul := consApp_mul f g

theorem consMap_id (U : C) (X : Strings C n) : consMap (𝟙 U) (𝟙 X) = 𝟙 (cons U X) := by
  refine Diagram.Hom.ext ?_
  funext i j a
  cases i using Fin.cases <;> cases j using Fin.cases
  · rfl
  · exact id_tensorHom_id _ _
  · exact (not_le_of_gt (Fin.succ_pos _) a).elim
  · rfl

theorem consMap_comp (p : V ⟶ W) (q : Y ⟶ Z) :
    consMap (f ≫ p) (g ≫ q) = consMap f g ≫ consMap p q := by
  refine Diagram.Hom.ext ?_
  funext i j a
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact (Category.id_comp (𝟙 (𝟙_ C))).symm
  · rename_i j
    exact (tensorHom_comp_tensorHom f (g.app (bot_le : ⊥ ≤ j)) p (q.app _)).symm
  · exact (not_le_of_gt (Fin.succ_pos _) a).elim
  · rfl

/-- Reconstruct from one letter and the tail. -/
def join (C : Type*) [Category* C] [MonoidalCategory C] (n : ℕ) :
    C × Strings C n ⥤ Strings C (n+1) where
  obj X := cons X.1 X.2
  map f := consMap f.1 f.2
  map_id _ := consMap_id _ _
  map_comp s t := consMap_comp s.1 s.2 t.1 t.2

end CatLib.TensorNerve
