/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:08:31 +08:00
-/
module

public import CatLib.HopfAlgebra.YetterDrinfeld.NicholsIdeal
public import CatLib.HopfAlgebra.YetterDrinfeld.BraidedHopfAlgebra

/-! # The graded ideal and coproduct criterion in EGNO 8.25.9

The proposition also states its condition explicitly for graded two-sided ideals.
The two-sided ideal, grading and coproduct inclusions alone are closed under sums.
Here the input can even be an arbitrary linear coproduct without a counit.
-/

@[expose] public section
noncomputable section
namespace CatLib.YetterDrinfeld

open Coalgebra
open scoped TensorProduct
variable {k A : Type*} [Field k] [Ring A] [Algebra k A]

/-- The three conditions printed after “i.e.” in EGNO 8.25.9. -/
structure IsGradedCoproductIdeal (project : ℕ → Module.End k A) (comul : A →ₗ[k] A ⊗[k] A)
    (I : Submodule k A) : Prop where
  mul_left (a : A) : I ≤ I.comap (LinearMap.mul k A a)
  mul_right (a : A) : I ≤ I.comap ((LinearMap.mul k A).flip a)
  homogeneous (n : ℕ) : I ≤ I.comap (project n)
  comul_mem : I ≤ (LinearMap.range (I.subtype.lTensor A) ⊔ LinearMap.range (I.subtype.rTensor A)).comap comul

namespace IsGradedCoproductIdeal
variable {project : ℕ → Module.End k A} {comul : A →ₗ[k] A ⊗[k] A}

/-- Sums preserve the precise graded ideal and coproduct conditions. -/
theorem iSup {ι : Sort*} (I : ι → Submodule k A) (h : ∀ i, IsGradedCoproductIdeal project comul (I i)) :
    IsGradedCoproductIdeal project comul (⨆ i, I i) := by
  let J := ⨆ i, I i
  have inc (i : ι) : I i ≤ J := le_iSup I i
  have stable (f : Module.End k A) (hf : ∀ i, I i ≤ (I i).comap f) : J ≤ J.comap f :=
    iSup_le fun i => (hf i).trans (Submodule.comap_mono (inc i))
  refine ⟨fun a => stable _ fun i => (h i).mul_left a,
    fun a => stable _ fun i => (h i).mul_right a,
    fun n => stable _ fun i => (h i).homogeneous n, ?_⟩
  refine iSup_le fun i => (h i).comul_mem.trans (Submodule.comap_mono (sup_le_sup ?_ ?_))
  · have eq : J.subtype.comp (Submodule.inclusion (inc i)) = (I i).subtype := rfl
    rw [← eq, LinearMap.lTensor_comp]
    exact LinearMap.range_comp_le_range _ _
  · have eq : J.subtype.comp (Submodule.inclusion (inc i)) = (I i).subtype := rfl
    rw [← eq, LinearMap.rTensor_comp]
    exact LinearMap.range_comp_le_range _ _

/-- Among all such ideals contained in a fixed subspace there is a greatest one. -/
theorem exists_greatest (bound : Submodule k A) :
    ∃ I : Submodule k A, IsGreatest {J : Submodule k A | IsGradedCoproductIdeal project comul J ∧ J ≤ bound} I := by
  let eligible := {J : Submodule k A // IsGradedCoproductIdeal project comul J ∧ J ≤ bound}
  refine ⟨⨆ J : eligible, J.val, ⟨iSup _ (fun i => i.property.1), iSup_le fun i => i.property.2⟩, ?_⟩
  exact fun J h => le_iSup (fun i : eligible => i.val) ⟨J,h⟩

end IsGradedCoproductIdeal

variable (k) (V : Type*) [AddCommGroup V] [Module k V]
local notation "T" => TensorAlgebra k V
local notation "pieces" => (fun n : ℕ => LinearMap.range (TensorAlgebra.ι k : V →ₗ[k] T) ^ n)

/-- The largest graded ideal lying in degrees ≥ 2 with the printed coproduct inclusion,
for any linear coproduct on the tensor algebra. -/
theorem exists_largest_tensorCoproductIdeal (comul : T →ₗ[k] T ⊗[k] T) :
    ∃ I : Submodule k T, IsGreatest {J : Submodule k T |
      IsGradedCoproductIdeal (GradedAlgebra.proj pieces) comul J ∧ J ≤ tensorDegreesGeTwo k V} I :=
  IsGradedCoproductIdeal.exists_greatest _

variable (K : Type*) [Ring K] [HopfAlgebra k K] [Coalgebra k (TensorAlgebra k V)]

/-- The full subobject version applied to the structure maps of an actual
Yetter–Drinfeld braided Hopf algebra on the tensor algebra. -/
theorem BraidedHopfAlgebra.exists_largest_tensorIdeal (H : BraidedHopfAlgebra k K T) :
    ∃ I : Submodule k T, IsGreatest
      {J : Submodule k T | IsGradedHopfIdeal (GradedAlgebra.proj pieces) H.antipode H.action H.coaction.coact J ∧
        J ≤ tensorDegreesGeTwo k V} I :=
  exists_largest_tensorHopfIdeal k V H.antipode H.action H.coaction.coact

end CatLib.YetterDrinfeld

