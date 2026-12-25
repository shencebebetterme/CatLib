/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 10:12:15 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorNerve.Endomorphisms
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Commutation for separated subintervals

Endomorphisms supported on ordered subintervals commute, with a common
boundary allowed. This is the one-commutativity of Davydov §4.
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
variable (X : Diagram C I) {i j k l m n : I}
  (a : i ≤ j) (b : j ≤ k) (c : k ≤ l) (d : l ≤ m) (e : m ≤ n)

theorem append_extend (s : X.edge b ⟶ X.edge b) :
    X.append _ d (X.extend a b c s) = X.extend a b (c.trans d) s := by
  unfold extend
  rw [X.append_append]

theorem prepend_extend (s : X.edge c ⟶ X.edge c) :
    X.prepend a _ (X.extend b c d s) = X.extend (a.trans b) c d s := by
  unfold extend
  rw [X.prepend_append, X.prepend_prepend]

theorem separated (s : X.edge b ⟶ X.edge b) (t : X.edge d ⟶ X.edge d) :
    X.extend a b (c.trans (d.trans e)) s ≫ X.extend (a.trans (b.trans c)) d e t =
      X.extend (a.trans (b.trans c)) d e t ≫ X.extend a b (c.trans (d.trans e)) s := by
  rw [← X.append_extend a b c (d.trans e), ← X.prepend_extend (a.trans (b.trans c)) (le_refl l) d e]
  exact X.adjacent _ _ _ _

end Diagram

variable [BoundedOrder I] [BoundedOrder J] [BoundedOrder K] {F : C ⥤ D} [F.Monoidal]

/-- An arbitrary monoidal functor has commuting cochains on ordered blocks. -/
theorem act_commute {f : I →o K} {g : J →o K} (h : f ⊤ ≤ g ⊥)
    (s : Cochains F I) (t : Cochains F J) : Commute (act f s) (act g t) := by
  apply cochain_ext
  intro X
  exact ((Diagram.image F X).separated (bot_le : ⊥ ≤ f ⊥)
    (f.monotone (bot_le : (⊥ : I) ≤ ⊤)) h
    (g.monotone (bot_le : (⊥ : J) ≤ ⊤)) le_top
    (s.asHom.app (X.restrict f)) (t.asHom.app (X.restrict g))).symm

end CatLib.TensorNerve
