/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 01:19:48 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.Coextension

/-! # Additivity of coextensions and the first comultiplication identity
-/

@[expose] public section
noncomputable section
namespace CatLib.Bar
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] (G : Comonad C)
local notation "P" => power (Comonad.toFunctor G)
local notation "T" => term (Comonad.toFunctor G)
variable {X X' Y Y' Z : C}

variable [Preadditive C] [G.toFunctor.Additive]

theorem powerAdditive (G : C ⥤ C) [G.Additive] (n : ℕ) : (power G n).Additive := by
  induction n with
  | zero => exact inferInstanceAs (𝟭 C).Additive
  | succ n ih =>
    rw [power_succ]
    infer_instance

attribute [local instance] powerAdditive

theorem coextend_sub (g h : G.obj X ⟶ Y) :
    coextend G (g - h) = coextend G g - coextend G h := by
  rw [coextend, coextend, coextend, CategoryTheory.Functor.map_sub, Preadditive.comp_sub]

variable (n m : ℕ)

theorem extendAt_sub (g h : T (m+1) X ⟶ Y) :
    extendAt G n m (g - h) = extendAt G n m g - extendAt G n m h := by
  induction m generalizing X with
  | zero =>
    rw [extendAt_zero, extendAt_zero, extendAt_zero, coextend_sub,
      CategoryTheory.Functor.map_sub]
  | succ m ih => exact ih (X := G.obj X) g h

theorem extendAt_zero_map :
    extendAt G n m (0 : T (m+1) X ⟶ Y) = 0 := by
  simpa only [sub_self] using extendAt_sub G n m (0 : T (m+1) X ⟶ Y) 0

/-- The defect of the extension in degree zero is the lift of
the coboundary. -/
theorem coextend_d (g : G.obj X ⟶ Y) :
    G.map (G.ε.app X) ≫ coextend G g =
      coextend G (d G.ε 1 X ≫ g) + G.map g := by
  rw [d_succ, Preadditive.sub_comp, coextend_sub]
  erw [← coextend_map G (G.ε.app X) g]
  have h : coextend G (G.ε.app (G.obj X) ≫ g) = G.map g := by
    rw [coextend, CategoryTheory.Functor.map_comp, G.right_counit_assoc]
  rw [d_zero, h, sub_add_cancel]

end CatLib.Bar
