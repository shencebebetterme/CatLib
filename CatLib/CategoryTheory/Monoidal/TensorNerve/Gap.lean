/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 10:12:50 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorNerve.Separation
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Endomorphisms in one gap of a monotone map

A cut partitions the vertices of a diagram into an initial and a final
part. An operation supported inside the intervening interval acts on the
whole restricted diagram, on just those edges that cross the cut.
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

variable {f : I →o K} {i j : K} {b : i ≤ j}

/-- A selected interval lies between two consecutive runs of vertices. -/
structure Gap (f : I →o K) {i j : K} (_ : i ≤ j) where
  before : I → Prop
  initial {x y : I} : x ≤ y → before y → before x
  left (x : I) : before x → f x ≤ i
  right (x : I) : ¬before x → j ≤ f x

namespace Gap
variable (p : Gap f b) (X : Diagram C K) (t : X.edge b ⟶ X.edge b)

/-- The endomorphism on one edge of the restricted diagram. -/
def component {x y : I} (a : x ≤ y) :
    X.edge (f.monotone a) ⟶ X.edge (f.monotone a) := by
  classical
  exact if h : p.before x ∧ ¬p.before y then X.extend (p.left x h.1) b (p.right y h.2) t
    else 𝟙 _

theorem cross {x y : I} (a : x ≤ y) (hx : p.before x) (hy : ¬p.before y) :
    p.component X t a = X.extend (p.left x hx) b (p.right y hy) t := by
  simp [component, hx,hy]

theorem outside {x y : I} (a : x ≤ y) (h : ¬(p.before x ∧ ¬p.before y)) :
    p.component X t a = 𝟙 _ := by simp only [component, dite_eq_right h]

theorem component_mul {x y z : I} (a : x ≤ y) (c : y ≤ z) :
    (X.mul (f.monotone a) (f.monotone c)).hom ≫ p.component X t (a.trans c) =
      (p.component X t a ⊗ₘ p.component X t c) ≫ (X.mul (f.monotone a) (f.monotone c)).hom := by
  by_cases hx : p.before x
  · by_cases hz : p.before z
    · have hy := p.initial c hz
      rw [p.outside _ _ _ (fun h => h.2 hz), p.outside _ _ a (fun h => h.2 hy),
        p.outside _ _ c (fun h => h.2 hz), id_tensorHom_id, comp_id, id_comp]
    rw [p.cross _ _ _ hx hz]
    by_cases hy : p.before y
    · rw [p.outside _ _ a (fun h => h.2 hy), p.cross _ _ c hy hz, id_tensorHom,
        ← X.prepend_extend (f.monotone a) (p.left y hy) b (p.right z hz), X.mul_prepend]
    · rw [p.outside _ _ c (fun h => hy h.1), p.cross _ _ a hx hy, tensorHom_id,
        ← X.append_extend (p.left x hx) b (p.right y hy) (f.monotone c), X.mul_append]
  · have hy : ¬p.before y := fun h => hx (p.initial a h)
    rw [p.outside _ _ _ (fun h => hx h.1), p.outside _ _ a (fun h => hx h.1),
      p.outside _ _ c (fun h => hy h.1), id_tensorHom_id, comp_id, id_comp]

/-- Acting inside a gap is natural on the restricted diagram itself. -/
def hom : X.restrict f ⟶ X.restrict f where
  app := p.component X t
  unit _ := by erw [p.outside _ _ _ (fun h => h.2 h.1), comp_id]
  mul := p.component_mul X t

end Gap

end CatLib.TensorNerve
