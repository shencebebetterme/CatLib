/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 23:42:06 +08:00
-/
module

public import CatLib.FusionCategory.Grading.TensorSupport
public import CatLib.FusionCategory.TensorClosedSimples

/-! # Simple labels of an arbitrary fusion subcategory -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
local notation "Sub" => ClosedSimpleClasses k C

/-- The simple labels of a tensor subcategory together with its closure operations. -/
def IsTensorSubcategory.simpleClasses {P : ObjectProperty C} (h : IsTensorSubcategory P) : Sub :=
  ClosedSimpleClasses.ofTensorClosed k (fun i => P i.rep) (h.of_iso (fusionUnitClassRepIso k).symm h.unit) (by
    intro i j l hi hj n
    obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero n)
    let := mono_of_nonzero_from_simple hf
    exact h.of_mono f (h.tensor hi hj))

theorem IsTensorSubcategory.simpleClasses_property {P : ObjectProperty C} (h : IsTensorSubcategory P) :
    (h.simpleClasses (k := k)).property = P := by
  funext X
  exact propext (h.iff_support k X).symm

end CatLib
