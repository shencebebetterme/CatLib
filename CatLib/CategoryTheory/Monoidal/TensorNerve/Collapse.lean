/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:02:18 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorNerve.Inputs
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Multiplying two, three or four adjacent edges

Use the multiplication maps of the diagram to identify the chosen
left-associated product with the long edge.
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

open Diagram TensorReassociation Twisting SimplexCategory Simplicial
namespace Low
section
variable {i j k l m : I} (X : Diagram D I) (a : i ≤ j) (b : j ≤ k) (c : k ≤ l) (d : l ≤ m)

def mul3 : (X.edge a ⊗ X.edge b) ⊗ X.edge c ≅ X.edge ((a.trans b).trans c) :=
  whiskerRightIso (X.mul a b) _ ≪≫ X.mul (a.trans b) c

def mul4 : ((X.edge a ⊗ X.edge b) ⊗ X.edge c) ⊗ X.edge d ≅ X.edge (((a.trans b).trans c).trans d) :=
  whiskerRightIso (mul3 X a b c) _ ≪≫ X.mul ((a.trans b).trans c) d

variable {X} {Y : Diagram D I} (f : X ⟶ Y)

@[reassoc] theorem mul3_natural :
    (mul3 X a b c).hom ≫ f.app ((a.trans b).trans c) =
      ((f.app a ⊗ₘ f.app b) ⊗ₘ f.app c) ≫ (mul3 Y a b c).hom := by
  simp only [mul3, Iso.trans_hom, whiskerRightIso_hom, Category.assoc, f.mul]
  rw [← Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, id_comp, f.mul,
    ← Category.assoc _ (_ ▷ _), ← tensorHom_id, tensorHom_comp_tensorHom, comp_id]

@[reassoc] theorem mul4_natural :
    (mul4 X a b c d).hom ≫ f.app (((a.trans b).trans c).trans d) =
      (((f.app a ⊗ₘ f.app b) ⊗ₘ f.app c) ⊗ₘ f.app d) ≫ (mul4 Y a b c d).hom := by
  simp only [mul4, Iso.trans_hom, whiskerRightIso_hom, Category.assoc, f.mul]
  rw [← Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, id_comp, mul3_natural,
    ← Category.assoc _ (_ ▷ _), ← tensorHom_id, tensorHom_comp_tensorHom, comp_id]

end

variable (F : C ⥤ D) [F.Monoidal]

def oneIso : (unary C).functor ⋙ F ≅ total F (Fin 2) := Iso.refl _

def twoIso : (binary C).functor ⋙ two (ofMonoidal D) F ≅ total F (Fin 3) :=
  NatIso.ofComponents (fun X => (image F X).mul
    (show (0 : Fin 3) ≤ 1 by decide) (show (1 : Fin 3) ≤ 2 by decide))
    (fun f => (Diagram.Hom.mul ((Diagram.map F _).map f) _ _).symm)

def threeIso : (ternary C).functor ⋙ three (ofMonoidal D) F ≅ total F (Fin 4) :=
  NatIso.ofComponents (fun X => mul3 (image F X)
    (show (0 : Fin 4) ≤ 1 by decide) (show (1 : Fin 4) ≤ 2 by decide)
    (show (2 : Fin 4) ≤ 3 by decide))
    (fun f => (mul3_natural _ _ _ ((Diagram.map F _).map f)).symm)

def fourIso : (quaternary C).functor ⋙ four (ofMonoidal D) F ≅ total F (Fin 5) :=
  NatIso.ofComponents (fun X => mul4 (image F X)
    (show (0 : Fin 5) ≤ 1 by decide) (show (1 : Fin 5) ≤ 2 by decide)
    (show (2 : Fin 5) ≤ 3 by decide) (show (3 : Fin 5) ≤ 4 by decide))
    (fun f => (mul4_natural _ _ _ _ ((Diagram.map F _).map f)).symm)

end Low

end CatLib.TensorNerve
