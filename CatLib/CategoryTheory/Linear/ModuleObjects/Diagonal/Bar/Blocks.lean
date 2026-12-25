/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:04:54 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Interval
public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Action
public import CatLib.CategoryTheory.Monoidal.TensorNerve.MapCons
public import CatLib.CategoryTheory.Monoidal.TensorNerve.ConsExtension


/-! # The diagonal action on a subinterval of a module diagram
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Diagonal.Bar
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
open scoped TensorProduct
variable {k H : Type u} [CommRing k] [Ring H] [Bialgebra k H]
open CatLib.TensorNerve Coalgebra
variable {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
variable {l m n : ℕ}
local notation "U" => forget k H C
open CatLib.TensorNerve.Diagram

variable (V : ModuleObjects k H C) (X : Strings (ModuleObjects k H C) n) {i j : Fin (n+1)}

/-- Extend the action on a single interval across the rest of the diagram. -/
def block (h : i ≤ j) (a : H) :
    (X.edge (bot_le : ⊥ ≤ ⊤)).obj ⟶ (X.edge (bot_le : ⊥ ≤ ⊤)).obj :=
  (image U X).extend bot_le h le_top ((X.edge h).ρ a).asHom

theorem block_succ (h : i ≤ j) (a : H) :
    block (cons V X) (Fin.succ_le_succ_iff.mpr h) a = V.obj ◁ block X h a := by
  let u := (mapCons U V X).hom
  let t := ((X.edge h).ρ a).asHom
  have e := extend_natural bot_le (Fin.succ_le_succ_iff.mpr h) le_top u
    (s := t) (t := t) ((id_comp _).trans (comp_id _).symm)
  change 𝟙 _ ≫ _ = _ ≫ 𝟙 _ at e
  rw [id_comp, comp_id] at e
  exact e.trans (cons_extend V.obj (image U X) h t)

/-- An arbitrary pair of operators extending over a prefix. -/
theorem block_prefix (j : Fin (n+1)) (s : V.obj ⟶ V.obj)
    (t : (X.edge (bot_le : ⊥ ≤ j)).obj ⟶ (X.edge (bot_le : ⊥ ≤ j)).obj) :
    (image U (cons V X)).append (bot_le : ⊥ ≤ j.succ) le_top (s ⊗ₘ t) =
      s ⊗ₘ (image U X).append bot_le le_top t := by
  let u := (mapCons U V X).hom
  have e := append_natural (bot_le : ⊥ ≤ j.succ) le_top u (s := s ⊗ₘ t) (t := s ⊗ₘ t)
    ((id_comp _).trans (comp_id _).symm)
  change 𝟙 _ ≫ _ = _ ≫ 𝟙 _ at e
  rw [id_comp, comp_id] at e
  exact e.trans (cons_append V.obj (image U X) (le_top : j ≤ ⊤) s t)

theorem block_start (j : Fin (n+1)) (a : H) :
    block X (bot_le : ⊥ ≤ j) a =
      (image U X).append (bot_le : ⊥ ≤ j) le_top ((X.edge bot_le).ρ a).asHom := by
  unfold block extend
  rw [prepend_self]

theorem block_zero (a : H) :
    block (cons V X) (le_refl (⊥ : Fin (n+2))) a =
      counit (R := k) a • 𝟙 _ := by
  rw [block_start]
  change (image U (cons V X)).append (le_refl ⊥) le_top
    (algebraMap k (End (𝟙_ C)) (counit (R := k) a)).asHom = _
  rw [Algebra.algebraMap_eq_smul_one, End.smul_asHom]
  have e := (image U (cons V X)).append_id (le_refl ⊥) le_top
  unfold Diagram.append at *
  rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]
  exact congrArg (fun t => counit (R := k) a • t) e

end CatLib.ModuleObjects.Diagonal.Bar
