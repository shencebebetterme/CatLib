/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:40:37 +08:00
-/
module

public import CatLib.FusionCategory.Connection.EdgeChange

/-! # Loop weights from a self-adjoint translation -/

@[expose] public section
noncomputable section
namespace CatLib.Connection
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096


open Category Limits
variable {k I : Type*} [Field k] [Fintype I] {C : Type*} [Category* C]
    [Preadditive C] [Linear k C] {V : I → C} {X G : C ⥤ C} {R S : I → I → Prop}
    (b : Basis k V) (h : Vertical V X R) (g : Vertical V G S)

namespace Vertical

/-- Turn an inclusion through the counit and read its coefficient
in the reverse edge basis. -/
def bend (a : X ⊣ X) (x y : I) : k :=
  (b.scale x).symm (h.into y x ≫ X.map (h.into x y) ≫ a.counit.app (V x))

variable (a : X ⊣ X)

theorem turn (x y : I) :
    X.map (h.into x y) ≫ a.counit.app (V x) = h.bend b a x y • h.out y x :=
  h.project b y x _

variable [X.Linear k]

theorem bend_unit (x y : I) :
    h.bend b a y x • (a.unit.app (V x) ≫ X.map (h.out x y)) = h.into y x := by
  have t := (a.homEquiv (V x) (V y)).apply_symm_apply (h.into y x)
  rw [Adjunction.homEquiv_symm_apply,h.turn b,Adjunction.homEquiv_apply,
    X.map_smul,Linear.comp_smul] at t
  exact t

theorem bend_ne (x y : I) (e : R x y) : h.bend b a x y ≠ 0 := by
  intro z
  have t := h.bend_unit b a y x
  rw [z,zero_smul] at t
  have r := h.dual x y e
  rw [← t,zero_comp] at r
  apply one_ne_zero (α := k)
  apply (b.scale y).injective
  rw [map_zero,b.scale_apply,one_smul,r]

theorem bend_rescale (w : I → I → k) (nz : ∀ x y, w x y ≠ 0) (x y : I) :
    (h.rescale w nz).bend b a x y = h.bend b a x y / (w x y * w y x) := by
  simp only [bend,rescale,Functor.map_smul,Linear.smul_comp,Linear.comp_smul,map_smul,
    smul_eq_mul,div_eq_mul_inv,mul_inv_rev]
  ring

end Vertical

end CatLib.Connection
