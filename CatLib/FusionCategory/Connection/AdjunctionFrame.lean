/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:10:20 +08:00
-/
module

public import CatLib.FusionCategory.Connection.EdgeAdjunction
public import CatLib.CategoryTheory.Semisimple.AdjunctionWeights

/-! # The edge ratios of a semisimple adjunction frame -/

@[expose] public section
noncomputable section
namespace CatLib.Connection
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096


open Category Semisimple
variable {k I : Type*} [Field k] [Fintype I] {C : Type*} [Category* C]
    [Abelian C] [Linear k C] {V : I → C} {X : C ⥤ C} {R : I → I → Prop}
    {a : X ⊣ X} {δ : k} {m : I → I → ℕ}
    (b : Basis k V) (M : AdjunctionFrame V m X a δ) (edge : ∀ i j, R i j ↔ m i j ≠ 0)

/-- Forget the extra weight coordinates of an adjunction frame. -/
def ofAdjunctionFrame : Vertical V X R where
  into := M.u
  out := M.v
  dual x y e := (M.split x y).1 ((edge x y).mp e)
  zero x y e := (M.split x y).2 (not_not.mp ((edge x y).not.mp e))
  resolve := M.total

theorem frame_bend (x y : I) (e : R y x) :
    (ofAdjunctionFrame M edge).bend b a x y = (M.z y x : k)⁻¹ := by
  apply (b.scale x).injective
  simp only [Vertical.bend,ofAdjunctionFrame,b.recover,M.cap,
    Linear.comp_smul,(M.split y x).1 ((edge y x).mp e),b.scale_apply]

theorem frame_ratio (x y : I) (e : R x y) (f : R y x) :
    (ofAdjunctionFrame M edge).bend b a x y / (ofAdjunctionFrame M edge).bend b a y x =
      (M.z x y : k) / (M.z y x : k) := by
  rw [frame_bend b M edge x y f,frame_bend b M edge y x e,inv_div_inv]

end CatLib.Connection
