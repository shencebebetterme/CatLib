/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:03:39 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorNerve.Cons
public import CatLib.CategoryTheory.Monoidal.TensorNerve.Extension
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Extending an interval after adjoining the first letter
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

variable {n : ℕ} (U : C) (X : Strings C n)
  {i j : Fin (n+1)} (a : i ≤ j)

/-- An operator acting after the new letter commutes with adjoining it. -/
theorem cons_prepend (t : X.edge a ⟶ X.edge a) :
    (cons U X).prepend (bot_le : ⊥ ≤ i.succ) (Fin.succ_le_succ_iff.mpr a) t =
      U ◁ X.prepend bot_le a t := by
  apply (cancel_epi ((cons U X).mul (bot_le : ⊥ ≤ i.succ) (Fin.succ_le_succ_iff.mpr a)).hom).mp
  rw [Diagram.mul_prepend]
  let b := (bot_le : ⊥ ≤ i)
  change (U ⊗ X.edge b) ◁ t ≫ (α_ U (X.edge b) (X.edge a)).hom ≫ U ◁ (X.mul b a).hom =
    ((α_ U (X.edge b) (X.edge a)).hom ≫ U ◁ (X.mul b a).hom) ≫ U ◁ X.prepend b a t
  rw [associator_naturality_right_assoc, Category.assoc, ← whiskerLeft_comp, ← whiskerLeft_comp,
    X.mul_prepend]

/-- An operator on a prefix including the new letter. -/
theorem cons_append (s : U ⟶ U) (t : X.edge (bot_le : ⊥ ≤ i) ⟶ X.edge (bot_le : ⊥ ≤ i)) :
    (cons U X).append (bot_le : ⊥ ≤ i.succ) (Fin.succ_le_succ_iff.mpr a) (s ⊗ₘ t) =
      s ⊗ₘ X.append bot_le a t := by
  apply (cancel_epi ((cons U X).mul (bot_le : ⊥ ≤ i.succ) (Fin.succ_le_succ_iff.mpr a)).hom).mp
  rw [Diagram.mul_append]
  let b := (bot_le : ⊥ ≤ i)
  change (s ⊗ₘ t) ▷ X.edge a ≫ (α_ U (X.edge b) (X.edge a)).hom ≫ U ◁ (X.mul b a).hom =
    ((α_ U (X.edge b) (X.edge a)).hom ≫ U ◁ (X.mul b a).hom) ≫ (s ⊗ₘ X.append b a t)
  rw [← tensorHom_id, associator_naturality_assoc, Category.assoc, ← id_tensorHom,
    tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, id_comp, comp_id, tensorHom_id, X.mul_append]

theorem cons_extend (t : X.edge a ⟶ X.edge a) :
    (cons U X).extend bot_le (Fin.succ_le_succ_iff.mpr a) le_top t =
      U ◁ X.extend bot_le a le_top t := by
  unfold Diagram.extend
  rw [cons_prepend, ← id_tensorHom, ← id_tensorHom]
  exact cons_append U X (le_top : j ≤ ⊤) (𝟙 U) _

end CatLib.TensorNerve
