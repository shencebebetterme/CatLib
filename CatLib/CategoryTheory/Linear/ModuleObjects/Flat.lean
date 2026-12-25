/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:38:26 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Commutators

/-! # Flat base change for centralizers
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {k K : Type*} [CommRing k] [Ring K] [Algebra k K]
  {A : Type*} [Ring A] [Algebra k A]

open scoped TensorProduct
variable (k K A)

theorem inclusion_rTensor (x : Subalgebra.center k K ⊗[k] A) :
    inclusion k K A x = (Subalgebra.center k K).val.toLinearMap.rTensor A x := rfl

variable [Module.Flat k A]

theorem fromCenter_injective : Function.Injective (fromCenter k K A) := by
  intro x y h
  exact Module.Flat.rTensor_preserves_injective_linearMap (M := A)
    (Subalgebra.center k K).val.toLinearMap Subtype.val_injective (congrArg Subtype.val h)

/-- A finite module generating family makes the center a kernel of finitely many
commutators. Tensoring with the flat second factor preserves this kernel. -/
theorem fromCenter_bijective [Module.Finite k K] : Function.Bijective (fromCenter k K A) := by
  obtain ⟨n,v,h⟩ := Module.Finite.exists_fin (R := k) (M := K)
  refine ⟨fromCenter_injective _ _ _, fun x => ?_⟩
  obtain ⟨t,ht⟩ := (Module.Flat.rTensor_exact A (exact_test k v h) x.val).mp (test_eq_zero k v x)
  exact ⟨t, Subtype.ext ht⟩

end CatLib.ModuleObjects
