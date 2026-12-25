/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:31:14 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Density.Tensor
public import CatLib.CategoryTheory.Linear.ModuleObjects.Balanced.ExtensionMonoidal
public import CatLib.CategoryTheory.Monoidal.TensorNerve.Functoriality


/-! # The scalar action is unchanged by extension out of any subinterval
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Density
open CategoryTheory Category Limits MonoidalCategory CatLib.ModuleObjects.Balanced
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {k K : Type*} [CommRing k] [CommRing K] [Algebra k K]
  {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [HasFiniteBiproducts C] [HasCokernels C]
  [Module.Finite k K] [Module.Projective k K]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]

open CatLib.TensorNerve
variable {I : Type*} [Preorder I] (X : Diagram (ModuleObjects k K C) I)
  {i j l m : I} (a : i ≤ j) (b : j ≤ l) (c : l ≤ m) (r : K)

theorem prepend_mul : X.prepend a b (mul (X.edge b) r) = mul (X.edge (a.trans b)) r := by
  apply (cancel_epi (X.mul a b).hom).mp
  rw [Diagram.mul_prepend, whiskerLeft_mul, mul_commutes]

theorem append_mul : X.append a b (mul (X.edge a) r) = mul (X.edge (a.trans b)) r := by
  apply (cancel_epi (X.mul a b).hom).mp
  rw [Diagram.mul_append, mul_whiskerRight, mul_commutes]

theorem extend_mul : X.extend a b c (mul (X.edge b) r) = mul (X.edge ((a.trans b).trans c)) r := by
  rw [Diagram.extend, prepend_mul, append_mul]

variable (Y : Diagram C I)

theorem extend_free (s : Y.edge b ⟶ Y.edge b) :
    (Diagram.image (extension k K C) Y).extend a b c
        ((extension k K C).map s ≫ mul (free _) r) =
      (extension k K C).map (Y.extend a b c s) ≫ mul (free _) r := by
  rw [Diagram.extend_comp, ← Diagram.map_extend]
  exact congrArg ((extension k K C).map (Y.extend a b c s) ≫ ·)
    (extend_mul (Diagram.image (extension k K C) Y) a b c r)

end CatLib.ModuleObjects.Density
