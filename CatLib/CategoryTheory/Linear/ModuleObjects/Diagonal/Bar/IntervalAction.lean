/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:05:41 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Blocks
public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Representation


/-! # A tensor supported on an interval acts on exactly that block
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

/-- The standard diagram of a tuple. -/
abbrev diagram (X : Fin n → ModuleObjects k H C) :=
  (tuples (ModuleObjects k H C) n).functor.obj X

theorem action_prefix (X : Fin (n+1) → ModuleObjects k H C) (j : Fin (n+1))
    (ih : ∀ a, (action (fun i => X i.succ) (interval k H 0 j a)).asHom =
      block (diagram (fun i => X i.succ)) (bot_le : ⊥ ≤ j) a) (a : H) :
    (action X (interval k H 0 j.succ a)).asHom =
      block (diagram X) (bot_le : ⊥ ≤ j.succ) a := by
  let Y := diagram (fun i => X i.succ)
  let b := (bot_le : ⊥ ≤ j)
  rw [block_start]
  change (action X (Algebra.TensorProduct.map (AlgHom.id k H) (interval k H 0 j)
    (comul (R := k) a))).asHom =
    (image U (cons (X 0) Y)).append (bot_le : ⊥ ≤ j.succ) le_top
      ((external (X 0) (Y.edge b)).ρ (comul (R := k) a)).asHom
  generalize comul (R := k) a = t
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    change (action X (pair x (interval k H 0 j y))).asHom = _
    rw [action_pair, ih, block_start, external_tmul]
    exact (block_prefix (X 0) Y j _ _).symm
  | add x y hx hy =>
    rw [map_add, map_add, map_add, End.add_asHom, End.add_asHom, hx, hy]
    simp only [Diagram.append, MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp,
      Preadditive.comp_add]

theorem action_interval (X : Fin n → ModuleObjects k H C)
    {i j : Fin (n+1)} (h : i ≤ j) (a : H) :
    (action X (interval k H i j a)).asHom = block (diagram X) h a := by
  induction n generalizing a with
  | zero =>
    obtain rfl : i = ⊥ := Fin.ext (by omega)
    obtain rfl : j = ⊥ := Fin.ext (by omega)
    rw [block_start]
    exact ((image U (diagram X)).append_self (le_refl ⊥) _).symm
  | succ n ih =>
    let Y := diagram (fun i => X i.succ)
    cases i using Fin.cases <;> cases j using Fin.cases
    · rw [interval_zero, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, End.smul_asHom]
      exact (block_zero (X 0) Y a).symm
    · exact action_prefix X _ (ih _ bot_le) a
    · exact (not_le_of_gt (Fin.succ_pos _) h).elim
    · rename_i i j
      rw [interval_succ, action_pair, map_one, ih _ (Fin.succ_le_succ_iff.mp h)]
      exact (id_tensorHom _ _).trans ((block_succ (X 0) Y (Fin.succ_le_succ_iff.mp h) a).symm)

/-- Evaluate any iterated diagonal after a change of vertices. -/
theorem act_diagonal (g : Fin (n+1) →o Fin (m+1)) (a : H) :
    act g (representation k H C n (diagonal k H n a)) =
      representation k H C m (interval k H (g ⊥) (g ⊤) a) := by
  apply word_ext
  intro X
  rw [act_app, representation_diagonal, representation_app,
    action_interval X (g.monotone (bot_le : (⊥ : Fin (n+1)) ≤ ⊤))]
  rfl

/-- Select the two endpoints of a subinterval. -/
def endpoints {i j : Fin (n+1)} (h : i ≤ j) : Fin 2 →o Fin (n+1) where
  toFun := Fin.cases i (fun _ => j)
  monotone' := by
    refine Fin.monotone_iff_le_succ.mpr ?_
    intro x
    obtain rfl : x = 0 := Fin.ext (by omega)
    exact h

theorem act_interval (g : Fin (n+1) →o Fin (m+1)) {i j : Fin (n+1)} (h : i ≤ j) (a : H) :
    act g (representation k H C n (interval k H i j a)) =
      representation k H C m (interval k H (g i) (g j) a) := by
  have e : act (endpoints h) (representation k H C 1 (diagonal k H 1 a)) =
      representation k H C n (interval k H i j a) := act_diagonal (endpoints h) a
  rw [← e, ← act_comp, act_diagonal]
  rfl

end CatLib.ModuleObjects.Diagonal.Bar
