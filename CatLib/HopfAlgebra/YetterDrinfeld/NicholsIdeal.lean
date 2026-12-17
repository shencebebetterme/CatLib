/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:58:31 +08:00
-/
module

public import Mathlib.LinearAlgebra.TensorAlgebra.Grading
public import Mathlib.RingTheory.Coalgebra.Quotient
public import Mathlib.Algebra.Algebra.Bilinear

/-! # The largest homogeneous braided Hopf ideal (EGNO 8.25.9)

The sum argument uses the underlying linear maps of a braided Hopf algebra.
It never requires its coproduct to preserve the ordinary tensor product
multiplication. In particular it applies to the braided coproduct on a tensor
algebra of Yetter–Drinfeld modules in any dimension.
-/

@[expose] public section
noncomputable section
namespace CatLib.YetterDrinfeld
open TensorProduct Coalgebra
open scoped TensorProduct

variable {k A K : Type*} [Field k] [Ring A] [Algebra k A] [CoalgebraStruct k A]
  [AddCommGroup K] [Module k K]

/-- The linear conditions on a homogeneous braided Hopf ideal. The action
and coaction refer to the ambient Yetter–Drinfeld category. -/
structure IsGradedHopfIdeal (project : ℕ → Module.End k A) (antipode : Module.End k A)
    (act : K → Module.End k A) (coact : A →ₗ[k] K ⊗[k] A) (I : Submodule k A) : Prop where
  mul_left (a : A) : I ≤ I.comap (LinearMap.mul k A a)
  mul_right (a : A) : I ≤ I.comap ((LinearMap.mul k A).flip a)
  homogeneous (n : ℕ) : I ≤ I.comap (project n)
  antipode_mem : I ≤ I.comap antipode
  action_mem (h : K) : I ≤ I.comap (act h)
  coaction_mem : I ≤ (LinearMap.range (I.subtype.lTensor K)).comap coact
  coideal : I.IsCoideal

namespace IsGradedHopfIdeal
variable {project : ℕ → Module.End k A} {antipode : Module.End k A}
  {act : K → Module.End k A} {coact : A →ₗ[k] K ⊗[k] A}

omit [CoalgebraStruct k A] in
private theorem range_lTensor_mono (V : Type*) [AddCommGroup V] [Module k V]
    {I J : Submodule k A} (h : I ≤ J) :
    LinearMap.range (I.subtype.lTensor V) ≤ LinearMap.range (J.subtype.lTensor V) := by
  have eq : J.subtype.comp (Submodule.inclusion h) = I.subtype := rfl
  rw [← eq, LinearMap.lTensor_comp]
  exact LinearMap.range_comp_le_range _ _

omit [CoalgebraStruct k A] in
private theorem range_rTensor_mono (V : Type*) [AddCommGroup V] [Module k V]
    {I J : Submodule k A} (h : I ≤ J) :
    LinearMap.range (I.subtype.rTensor V) ≤ LinearMap.range (J.subtype.rTensor V) := by
  have eq : J.subtype.comp (Submodule.inclusion h) = I.subtype := rfl
  rw [← eq, LinearMap.rTensor_comp]
  exact LinearMap.range_comp_le_range _ _

/-- Arbitrary sums of graded Hopf ideals remain graded Hopf ideals, including
stability under the action and coaction of the base Hopf algebra. -/
theorem iSup {ι : Sort*} (I : ι → Submodule k A)
    (h : ∀ i, IsGradedHopfIdeal project antipode act coact (I i)) :
    IsGradedHopfIdeal project antipode act coact (⨆ i, I i) := by
  let J := ⨆ i, I i
  have inc (i : ι) : I i ≤ J := le_iSup I i
  have stable (f : Module.End k A) (hf : ∀ i, I i ≤ (I i).comap f) : J ≤ J.comap f :=
    iSup_le fun i => (hf i).trans (Submodule.comap_mono (inc i))
  refine ⟨fun a => stable _ fun i => (h i).mul_left a,
    fun a => stable _ fun i => (h i).mul_right a,
    fun n => stable _ fun i => (h i).homogeneous n,
    stable _ fun i => (h i).antipode_mem,
    fun g => stable _ fun i => (h i).action_mem g,
    iSup_le fun i => (h i).coaction_mem.trans (Submodule.comap_mono (range_lTensor_mono K (inc i))), ?_⟩
  apply (Submodule.isCoideal_iff_comul_mem J).mpr
  have ci (i : ι) := (Submodule.isCoideal_iff_comul_mem (I i)).mp (h i).coideal
  have ε : J ≤ LinearMap.ker (counit (R := k)) := iSup_le fun i x hx => (ci i).1 x hx
  have δ : J ≤ (LinearMap.range (J.subtype.lTensor A) ⊔
      LinearMap.range (J.subtype.rTensor A)).comap (comul (R := k)) :=
    iSup_le fun i x hx => (sup_le_sup (range_lTensor_mono A (inc i))
      (range_rTensor_mono A (inc i))) ((ci i).2 x hx)
  exact ⟨fun _ hx => ε hx, fun _ hx => δ hx⟩

/-- Sum of all graded braided Hopf ideals inside the prescribed subspace. -/
def largest (project : ℕ → Module.End k A) (antipode : Module.End k A)
    (act : K → Module.End k A) (coact : A →ₗ[k] K ⊗[k] A) (bound : Submodule k A) :
    Submodule k A := ⨆ I : {I : Submodule k A // IsGradedHopfIdeal project antipode act coact I ∧ I ≤ bound}, I.val

/-- The sum has the required stability and contains every candidate. -/
theorem largest_isGreatest (bound : Submodule k A) :
    IsGreatest {I : Submodule k A | IsGradedHopfIdeal project antipode act coact I ∧ I ≤ bound}
      (largest project antipode act coact bound) :=
  ⟨⟨iSup _ (fun i => i.property.1), iSup_le (fun i => i.property.2)⟩,
    fun I h => le_iSup (fun i : {J : Submodule k A // IsGradedHopfIdeal project antipode act coact J ∧ J ≤ bound} => i.val) ⟨I,h⟩⟩

end IsGradedHopfIdeal

variable (k) (V : Type*) [AddCommGroup V] [Module k V]
local notation "T" => TensorAlgebra k V
local notation "pieces" => (fun n : ℕ => LinearMap.range (TensorAlgebra.ι k : V →ₗ[k] T) ^ n)

/-- The sum of the tensor powers of degree at least two. -/
def tensorDegreesGeTwo : Submodule k T := ⨆ n : ℕ, pieces (n + 2)

/-- EGNO 8.25.9 for the actual graded tensor algebra, with the structural
maps of its braided Hopf algebra as input. No finite-dimensionality or
ordinary bialgebra instance is used. -/
theorem exists_largest_tensorHopfIdeal [CoalgebraStruct k T] (antipode : Module.End k T)
    (act : K → Module.End k T) (coact : T →ₗ[k] K ⊗[k] T) :
    ∃ I : Submodule k T, IsGreatest
      {J : Submodule k T | IsGradedHopfIdeal (GradedAlgebra.proj pieces) antipode act coact J ∧
        J ≤ tensorDegreesGeTwo k V} I :=
  ⟨_, IsGradedHopfIdeal.largest_isGreatest _⟩

end CatLib.YetterDrinfeld

