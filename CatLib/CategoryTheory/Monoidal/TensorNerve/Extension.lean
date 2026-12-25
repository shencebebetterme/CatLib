/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 10:00:21 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorNerve.Diagram
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Extending endomorphisms out of a subinterval

A map on one interval acts on any larger interval by tensoring with
identities on the complement and using the specified multiplication.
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
variable (X : Diagram C I) {i j k l : I} (a : i ≤ j) (b : j ≤ k) (c : k ≤ l)

/-- Act on a suffix. -/
def prepend (t : X.edge b ⟶ X.edge b) : X.edge (a.trans b) ⟶ X.edge (a.trans b) :=
  (X.mul a b).inv ≫ X.edge a ◁ t ≫ (X.mul a b).hom

/-- Act on a prefix. -/
def append (t : X.edge a ⟶ X.edge a) : X.edge (a.trans b) ⟶ X.edge (a.trans b) :=
  (X.mul a b).inv ≫ t ▷ X.edge b ≫ (X.mul a b).hom

/-- Act on a middle interval. -/
def extend (t : X.edge b ⟶ X.edge b) :
    X.edge ((a.trans b).trans c) ⟶ X.edge ((a.trans b).trans c) :=
  X.append _ c (X.prepend a b t)

@[reassoc] theorem mul_prepend (t : X.edge b ⟶ X.edge b) :
    (X.mul a b).hom ≫ X.prepend a b t = X.edge a ◁ t ≫ (X.mul a b).hom := by simp [prepend]

@[reassoc] theorem mul_append (t : X.edge a ⟶ X.edge a) :
    (X.mul a b).hom ≫ X.append a b t = t ▷ X.edge b ≫ (X.mul a b).hom := by simp [append]

@[simp] theorem prepend_self (t : X.edge a ⟶ X.edge a) :
    X.prepend (le_refl i) a t = t := by
  apply (cancel_epi (λ_ (X.edge a)).hom).mp
  rw [← X.left a, Category.assoc, X.mul_prepend, ← whisker_exchange_assoc,
    X.left, leftUnitor_naturality]

@[simp] theorem append_self (t : X.edge a ⟶ X.edge a) :
    X.append a (le_refl j) t = t := by
  apply (cancel_epi (ρ_ (X.edge a)).hom).mp
  rw [← X.right a, Category.assoc, X.mul_append, whisker_exchange_assoc,
    X.right, rightUnitor_naturality]

@[simp] theorem extend_self (t : X.edge a ⟶ X.edge a) :
    X.extend (le_refl i) a (le_refl j) t = t := by simp [extend]

@[simp] theorem prepend_id : X.prepend a b (𝟙 _) = 𝟙 _ := by simp [prepend]
@[simp] theorem append_id : X.append a b (𝟙 _) = 𝟙 _ := by simp [append]
@[simp] theorem extend_id : X.extend a b c (𝟙 _) = 𝟙 _ := by simp [extend]

theorem prepend_comp (s t : X.edge b ⟶ X.edge b) :
    X.prepend a b (s ≫ t) = X.prepend a b s ≫ X.prepend a b t := by simp [prepend]

theorem append_comp (s t : X.edge a ⟶ X.edge a) :
    X.append a b (s ≫ t) = X.append a b s ≫ X.append a b t := by simp [append]

theorem extend_comp (s t : X.edge b ⟶ X.edge b) :
    X.extend a b c (s ≫ t) = X.extend a b c s ≫ X.extend a b c t := by
  rw [extend, prepend_comp, append_comp, extend, extend]

variable {X} {Y : Diagram C I} (f : X ⟶ Y)

theorem prepend_natural {s : X.edge b ⟶ X.edge b} {t : Y.edge b ⟶ Y.edge b}
    (h : f.app b ≫ t = s ≫ f.app b) :
    f.app (a.trans b) ≫ Y.prepend a b t = X.prepend a b s ≫ f.app (a.trans b) := by
  apply (cancel_epi (X.mul a b).hom).mp
  rw [f.mul_assoc, Y.mul_prepend, X.mul_prepend_assoc, f.mul, ← Category.assoc, ← Category.assoc]
  simp only [← id_tensorHom, tensorHom_comp_tensorHom, comp_id, id_comp, h]

theorem append_natural {s : X.edge a ⟶ X.edge a} {t : Y.edge a ⟶ Y.edge a}
    (h : f.app a ≫ t = s ≫ f.app a) :
    f.app (a.trans b) ≫ Y.append a b t = X.append a b s ≫ f.app (a.trans b) := by
  apply (cancel_epi (X.mul a b).hom).mp
  rw [f.mul_assoc, Y.mul_append, X.mul_append_assoc, f.mul, ← Category.assoc, ← Category.assoc]
  simp only [← tensorHom_id, tensorHom_comp_tensorHom, comp_id, id_comp, h]

theorem extend_natural {s : X.edge b ⟶ X.edge b} {t : Y.edge b ⟶ Y.edge b}
    (h : f.app b ≫ t = s ≫ f.app b) :
    f.app ((a.trans b).trans c) ≫ Y.extend a b c t =
      X.extend a b c s ≫ f.app ((a.trans b).trans c) :=
  append_natural _ c f (prepend_natural a b f h)

end Diagram

end CatLib.TensorNerve
