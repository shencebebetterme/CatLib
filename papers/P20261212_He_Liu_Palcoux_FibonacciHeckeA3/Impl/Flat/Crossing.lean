/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Flat.Network
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Horizontal.System

/-! # Crossing matrices on the vertical graph -/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.Flat.Network
open CategoryTheory CatLib.Connection
open Horizontal (edge)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- Off the two vertical edges the stored blocks vanish. -/
def Support (N : Network) : Prop :=
  ∀ x y, 0 < N.d x y → ∀ v z, 0 < N.d v z → ¬ (edge x v ∧ edge y z) →
    (N.D x y v z).data.limit = 0 ∧ (N.E x y v z).data.limit = 0

variable {N : Network} {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
    {V : Label → C} {X G : C ⥤ C} {χ : G ⋙ X ≅ X ⋙ G}
    {g : Vertical V G edge} {h : Connection.Horizontal V X N.d}
    {c : Crossing ℂ h g χ} (supp : N.Support) (disp : Horizontal.Displays c N.D N.E)
include supp disp

theorem eq_D : c.D = N.direct := by
  funext x y v z a b
  by_cases u : edge x v ∧ edge y z
  · exact congrFun (congrFun (disp x y v z u.1 u.2).1 a) b
  have w := (supp x y a.pos v z b.pos u).1
  rw [c.d_zero _ _ _ _ u]
  change 0 = ((N.D x y v z).data.t a b 0).val / _
  rw [zero_of_limit _ w,zero_div]

theorem eq_E : c.E = N.inverse := by
  funext x y v z a b
  by_cases u : edge x v ∧ edge y z
  · exact congrFun (congrFun (disp x y v z u.1 u.2).2 a) b
  have w := (supp x y b.pos v z a.pos u).2
  rw [c.e_zero _ _ _ _ u]
  change 0 = ((N.E x y v z).data.t a b 0).val / _
  rw [zero_of_limit _ w,zero_div]

variable [X.Additive] [G.Additive] [X.Linear ℂ] [G.Linear ℂ]
    (s : Connection.Basis ℂ V)

theorem slide_cap {x v} (uv : edge x v) (p : X ⋙ X ⟶ 𝟭 C) (flat : FlatCap χ p) :
    h.cap s p v = stepCap N.direct x v (h.cap s p x) := by
  rw [c.transport_cap s x v uv p flat,eq_D supp disp]

theorem slide_tri {x v} (uv : edge x v) (m : X ⋙ X ⟶ X) (flat : FlatTri χ m) :
    h.tri s m v = stepTri N.direct N.inverse x v (h.tri s m x) := by
  rw [c.transport_tri s x v uv m flat,eq_D supp disp,eq_E supp disp]

end CatLib.MoritaClassification.Flat.Network
