/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 01:58:35 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.YonedaLift

/-! # One-cocycles and degenerate simplices in the bar construction

The cocycle equation forces a one-cocycle to vanish on the
comultiplication. A two-coboundary need not vanish on degeneracies.
-/

@[expose] public section
noncomputable section
namespace CatLib.Bar
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [Preadditive C] (G : Comonad C)
local notation "∂" => d (Comonad.ε G)
variable {X Y : C}

@[reassoc]
theorem degeneracy_d (X : C) :
    G.map (G.δ.app X) ≫ ∂ 2 X = G.ε.app (G.obj X) ≫ G.δ.app X := by
  change G.map (G.δ.app X) ≫
    (Sub.sub (G.map (G.map (G.ε.app X))) (Sub.sub (G.map (G.ε.app (G.obj X))) (G.ε.app (G.obj (G.obj X))))) = _
  erw [Preadditive.comp_sub, Preadditive.comp_sub, ← CategoryTheory.Functor.map_comp,
    ← CategoryTheory.Functor.map_comp, G.right_counit, G.left_counit, G.counit_naturality,
    sub_sub_cancel]

theorem one_normalized [Epi (G.ε.app (G.obj X))] (g : G.obj (G.obj X) ⟶ Y)
    (hg : ∂ 2 X ≫ g = 0) : G.δ.app X ≫ g = 0 := by
  apply zero_of_epi_comp (G.ε.app (G.obj X))
  rw [← degeneracy_d_assoc, hg, comp_zero]

variable [G.toFunctor.Additive]

theorem one_lift_normalized [Epi (G.ε.app (G.obj X))] (g : G.obj (G.obj X) ⟶ Y)
    (hg : ∂ 2 X ≫ g = 0) :
    G.map (G.δ.app X) ≫ liftMap G 1 (X := X) g 1 = 0 := by
  have h : G.δ.app X ≫ coextend G (X := G.obj X) g = 0 := by
    rw [coextend, ← G.coassoc_assoc, ← CategoryTheory.Functor.map_comp,
      one_normalized G g hg, G.toFunctor.map_zero, comp_zero]
  change G.map (G.δ.app X) ≫ ((-1 : ℤ)^(1*1) •
    (𝟙 _ ≫ G.map (coextend G (X := G.obj X) g))) = 0
  rw [id_comp, Preadditive.comp_zsmul, ← CategoryTheory.Functor.map_comp, h,
    G.toFunctor.map_zero, smul_zero]

omit [G.toFunctor.Additive] in
/-- A coboundary with nonzero restriction to a degeneracy when
the counits are epi and `X` is nonzero. -/
theorem degeneracy_coboundary (X : C) :
    G.map (G.δ.app X) ≫ ∂ 2 X ≫ G.ε.app (G.obj X) ≫ G.ε.app X =
      G.ε.app (G.obj X) ≫ G.ε.app X := by
  rw [degeneracy_d_assoc, G.left_counit_assoc]

end CatLib.Bar
