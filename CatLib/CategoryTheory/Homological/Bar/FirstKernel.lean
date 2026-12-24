/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:01:56 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.Normalized

/-! # Splitting the universal one-cocycle

The negative of the first bar differential factors through the
kernel of the augmentation. Its coextension splits off exactly
the quotient by the innermost degeneracy. No preservation of
kernels by the comonad is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.Bar
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [Preadditive C] (G : Comonad C)
local notation "∂" => d (Comonad.ε G)
local notation "P" => power (Comonad.toFunctor G)
local notation "T" => term (Comonad.toFunctor G)
variable {X Y Z W : C} {m n i : ℕ}
variable [HasKernels C]

/-- The sign is chosen so that the splitting is just `G.map ι`. -/
def kernelCycle (X : C) : G.obj (G.obj X) ⟶ kernel (G.ε.app X) :=
  kernel.lift _ (-∂ 1 X) (by
    rw [Preadditive.neg_comp]
    exact (congrArg Neg.neg (d_comp_d G.ε 0 X)).trans neg_zero)

@[reassoc (attr := simp)]
theorem kernelCycle_ι (X : C) :
    kernelCycle G X ≫ kernel.ι (G.ε.app X) = -∂ 1 X := kernel.lift_ι ..

theorem kernelCycle_closed (X : C) : ∂ 2 X ≫ kernelCycle G X = 0 := by
  rw [← cancel_mono (kernel.ι (G.ε.app X)), assoc, kernelCycle_ι,
    Preadditive.comp_neg, d_comp_d, neg_zero, zero_comp]

variable [G.toFunctor.Additive]

theorem kernelCycle_restrict (X : C) :
    G.map (kernel.ι (G.ε.app X)) ≫ kernelCycle G X =
      G.ε.app (kernel (G.ε.app X)) := by
  rw [← cancel_mono (kernel.ι (G.ε.app X)), assoc, kernelCycle_ι,
    Preadditive.comp_neg, d_succ, Preadditive.comp_sub, d_zero]
  erw [← CategoryTheory.Functor.map_comp, kernel.condition, G.toFunctor.map_zero,
    zero_sub, neg_neg, G.counit_naturality]

@[reassoc]
theorem kernelCycle_section (X : C) :
    G.map (kernel.ι (G.ε.app X)) ≫ coextend G (X := G.obj X) (kernelCycle G X) = 𝟙 _ := by
  rw [coextend_map, kernelCycle_restrict, coextend, G.right_counit]

theorem kernelCycle_projection (X : C) :
    coextend G (X := G.obj X) (kernelCycle G X) ≫ G.map (kernel.ι (G.ε.app X)) =
      𝟙 _ - G.map (G.ε.app X) ≫ G.δ.app X := by
  rw [coextend, assoc, ← CategoryTheory.Functor.map_comp, kernelCycle_ι, d_succ,
    d_zero, G.toFunctor.map_neg, CategoryTheory.Functor.map_sub, Preadditive.comp_neg,
    Preadditive.comp_sub]
  erw [← G.delta_naturality, G.right_counit, neg_sub]

end CatLib.Bar
