/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 10:00:48 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorNerve.Extension
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Nested intervals and disjoint intervals

Rebracketing makes extension transitive, while the interchange law gives
commutation for adjacent intervals even when they share a vertex.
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

theorem prepend_prepend (t : X.edge c ⟶ X.edge c) :
    X.prepend a (b.trans c) (X.prepend b c t) = X.prepend (a.trans b) c t := by
  apply (cancel_epi (X.mul (a.trans b) c).hom).mp
  apply (cancel_epi ((X.mul a b).hom ▷ X.edge c)).mp
  rw [X.assoc_assoc, X.mul_prepend, ← whiskerLeft_comp_assoc, X.mul_prepend,
    whiskerLeft_comp, X.mul_prepend, ← whisker_exchange_assoc, X.assoc,
    associator_naturality_right_assoc, Category.assoc (X.edge a ◁ _)]

theorem append_append (t : X.edge a ⟶ X.edge a) :
    X.append (a.trans b) c (X.append a b t) = X.append a (b.trans c) t := by
  apply (cancel_epi (X.mul (a.trans b) c).hom).mp
  apply (cancel_epi ((X.mul a b).hom ▷ X.edge c)).mp
  rw [X.mul_append, ← comp_whiskerRight_assoc, X.mul_append, comp_whiskerRight,
    Category.assoc, X.assoc, X.assoc_assoc, X.mul_append, whisker_exchange_assoc,
    associator_naturality_left_assoc]

theorem prepend_append (t : X.edge b ⟶ X.edge b) :
    X.prepend a (b.trans c) (X.append b c t) = X.append (a.trans b) c (X.prepend a b t) := by
  apply (cancel_epi (X.mul (a.trans b) c).hom).mp
  apply (cancel_epi ((X.mul a b).hom ▷ X.edge c)).mp
  rw [X.assoc_assoc, X.mul_prepend, ← whiskerLeft_comp_assoc, X.mul_append,
    whiskerLeft_comp, X.mul_append, ← comp_whiskerRight_assoc, X.mul_prepend,
    comp_whiskerRight, Category.assoc, Category.assoc, X.assoc, associator_naturality_middle_assoc]

theorem extend_extend (t : X.edge c ⟶ X.edge c) :
    X.extend a ((b.trans c).trans d) e (X.extend b c d t) =
      X.extend (a.trans b) c (d.trans e) t := by
  unfold extend
  rw [X.prepend_append, X.prepend_prepend, X.append_append]

theorem adjacent (s : X.edge a ⟶ X.edge a) (t : X.edge b ⟶ X.edge b) :
    X.append a b s ≫ X.prepend a b t = X.prepend a b t ≫ X.append a b s := by
  apply (cancel_epi (X.mul a b).hom).mp
  rw [X.mul_append_assoc, X.mul_prepend_assoc, X.mul_prepend, X.mul_append,
    whisker_exchange_assoc]

end Diagram

end CatLib.TensorNerve
