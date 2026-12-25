/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 14:33:46 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.BimodulePowers.Realization
public import CatLib.CategoryTheory.Monoidal.TensorNerve.NestedCommutation


/-! # Every monotone map acts by ordered multiplication over its fibres

The extension from a subinterval contributes one on each exterior
piece. Repeated vertices in the restriction multiply adjacent labels
in their original order.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimodulePowers
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct CatLib.BimoduleCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable {k R : Type u} [CommRing k] [Ring R] [Algebra k R]
variable {n : ℕ}
open CatLib.TensorNerve
variable {S : Type u} [Ring S] [Algebra k S] {m : ℕ}
local notation "𝓑" => Modules k R

local notation "F" => 𝟭 (Modules k R)

theorem Coordinates.evaluate_act {X : Strings (Modules k R) m}
    {r : Fin (m+1) → R →ₐ[k] S} (c : Coordinates X r)
    (f : Fin (n+1) →o Fin (m+1)) (t : Cochains (F) (Fin (n+1))) :
    ∃ w : (X.edge (bot_le : ⊥ ≤ ⊤)).X, c.read _ w = 1 ∧
      c.read _ (underlying ((TensorNerve.act f t).asHom.app X) w) =
        contract (fun i => r (f i)) ((diagramEquiv k R n).symm t).val := by
  let a := (bot_le : ⊥ ≤ f ⊥)
  let b := f.monotone (bot_le : ⊥ ≤ ⊤)
  let d := (le_top : f ⊤ ≤ ⊤)
  obtain ⟨x,hx⟩ := c.reaches a
  obtain ⟨z,hz⟩ := c.reaches d
  obtain ⟨y,hy,e⟩ := (c.restrict f).evaluate t
  change c.read b y = 1 at hy
  refine ⟨glue X (a.trans b) d (glue X a b x y) z, ?_, ?_⟩
  · rw [c.mul, c.mul, hx, hy, hz, one_mul, one_mul]
  · rw [act_id_app]
    change c.read _ (underlying (X.extend a b d (t.asHom.app (X.restrict f)))
      (glue X (a.trans b) d (glue X a b x y) z)) = _
    rw [glue_extend, c.mul, c.mul, hx, hz, one_mul, mul_one]
    exact e

/-- The order-map formula, before any restriction of scalars to the centre. -/
theorem value_act (f : Fin (n+1) →o Fin (m+1)) (t : Cochains (F) (Fin (n+1))) :
    ((diagramEquiv k R m).symm (TensorNerve.act f t)).val =
      push k R f ((diagramEquiv k R n).symm t).val := by
  obtain ⟨w,h,e⟩ := (standard k R m).evaluate_act f t
  have hw : w = carrier k R m 1 := by
    rw [standard_read] at h
    exact (carrier k R m).symm_apply_eq.mp h
  rw [hw, standard_read, specialization, LinearEquiv.symm_apply_apply] at e
  exact e

end CatLib.BimodulePowers
