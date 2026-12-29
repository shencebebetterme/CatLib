/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:38:13 +08:00
-/
module

public import CatLib.FusionCategory.FSymbol.Basic
public import CatLib.TensorCategory.Recoupling.Pentagon

/-! # Gauges between normalized associators

For two normalized solutions the triangle equations force all unit
vertices to be rescaled by the same constant. Dividing all vertices
by this constant preserves the gauge action. -/

@[expose] public section
namespace FSymbol

variable {k S : Type*} [CommSemiring k] {N : S → S → S → Prop} {e : S}
    {F G : S → S → S → S → S → S → k} {g : S → S → S → kˣ}

/-- The gauge convention on F-symbols agrees with the recoupling convention. -/
theorem gauge_eq_recoupling (g : S → S → S → kˣ) (F : S → S → S → S → S → S → k) :
    gauge g F = CatLib.Recoupling.gaugeTransform g F := by
  funext a b c d x y
  simp only [gauge,CatLib.Recoupling.gaugeTransform,mul_inv,mul_assoc]

theorem exists_unital_gauge (h : Normalized N e F) (h' : Normalized N e G)
    (l : ∀ a, N e a a) (r : ∀ a, N a e a) (hg : gauge g F = G) :
    ∃ u, UnitalGauge e u ∧ gauge u F = G := by
  subst G
  have eq (s t v : S) (w : N s t v) : g s e s = g e t t := by
    have b := h' s t v w
    rw [gauge,h s t v w,mul_one] at b
    have a : g s e s * g s t v * (g e t t)⁻¹ * (g s t v)⁻¹ = 1 := Units.ext b
    rw [mul_right_comm,mul_inv_cancel_right] at a
    exact mul_inv_eq_one.mp a
  let c := fun (_ _ _ : S) => (g e e e)⁻¹
  refine ⟨c * g,fun s => ?_,?_⟩
  · simp only [Pi.mul_apply,c,eq e s s (l s) |>.symm,eq s e s (r s),inv_mul_cancel,and_self]
  · rw [gauge_mul]
    funext a b b' d x y
    simp only [gauge,c,inv_inv,mul_assoc,inv_mul_cancel,Units.val_one,one_mul]

end FSymbol
