/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:51:02 +08:00
-/
import CatLib.FusionCategory.Fermionic.IsingGenerator

/-! # Ground field, order of an Ising class and superization -/

open CategoryTheory CatLib

noncomputable section
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]

example : Nonempty (Witt.isingSubgroup k ≃+ ZMod 16) ∧
    Witt.isingSubgroup k ≤ (SuperWitt.baseChange k).ker :=
  ⟨Witt.ising_cyclic k, Witt.isingSubgroup_le_ker k⟩

example {X : Witt.Model k} (d : fusionGlobalFPDim (C := X.C) k = 4)
    (np : ¬ IsPointedTensorCategory (C := X.C)) :
    addOrderOf (Witt.classOf X) = 16 ∧ SuperWitt.baseChange k (Witt.classOf X) = 0 ∧
    ∃ j : LinearBraidedEmbedding k (SVec k) X.C,
      SuperWitt.IsMinimalExtension (SuperWitt.sVec k) X j :=
  ⟨X.order_of_ising d np, X.baseChange_ising d np, X.ising_marking d np⟩

example {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    (dim : fusionGlobalFPDim (C := C) ℂ = 4) (np : ¬ IsPointedTensorCategory (C := C)) :
    IsMugerNondegenerate C ∧ ∃ X : Witt.Model ℂ, Nonempty (LinearBraidedEquivalence ℂ C X.C) ∧
      (SuperWitt.baseChange ℂ).ker = AddSubgroup.zmultiples (Witt.classOf X) := by
  rw [Fermionic.kernel_eq_isingSubgroup]
  exact Witt.exists_ising_generator dim np
