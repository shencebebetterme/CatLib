/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:55:17 +08:00
-/
module

public import CatLib.TensorCategory.Semisimple.GradingSupport

/-! # The upper central series in arbitrary semisimple rank

EGNO 4.14.11–15. The argument comparing the series is independent of the
realization of the based ring. Thus it also applies to the regular matrices
used by the finite-rank fusion category API.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits GrothendieckRing
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C]
    [IsTensorCategory k C] (ss : ∀ X : C, IsFiniteSemisimple X)

local notation "B" => semisimpleBasedRingData k ss

/-- A representative satisfies the commutator test if and only if every
constituent of the product with its dual has its label in `S`. -/
theorem semisimple_commutator_test (S : Set (SimpleClass C)) (i : SimpleClass C) :
    simpleSupport S (i.rep ⊗ i.repᘁ) ↔ ∀ j, (B).coeff i ((B).dual i) j ≠ 0 → j ∈ S :=
  ⟨fun h j hj => h j ((semisimple_coeff_dual_ne_zero_iff k ss i j).mp hj),
    fun h j hj => h j ((semisimple_coeff_dual_ne_zero_iff k ss i j).mpr hj)⟩

/-- EGNO 4.14.11. Taking the Serre tensor closure of the commutator
generators corresponds to taking based-ring closure on their labels. -/
theorem semisimple_commutatorSubcategory_support (S : Set (SimpleClass C)) :
    commutatorSubcategory (simpleSupport S) = simpleSupport ((B).commutatorSupport S) := by
  have closed : IsTensorSubcategory (simpleSupport ((B).commutatorSupport S)) :=
    simpleSupport.isTensor_of_isClosedSupport k ss
      ⟨fun h => .unit h, fun h => .dual h, fun hi hj hc => .mul hi hj hc⟩
  funext X
  apply propext
  constructor
  · intro hx
    apply hx _ closed (closed.serre_of_semisimple ss)
    rintro V ⟨hV, hv⟩
    let i := SimpleClass.of V
    let d : i.rep ≅ V := SimpleClass.repOfIso V
    apply closed.of_iso d
    apply (simpleSupport.rep_iff _ i).mpr
    apply BasedRingData.Generated.of_mem
    exact (semisimple_commutator_test k ss S i).mp
      ((simpleSupport S).prop_of_mono (d ⊗ᵢ dualIso d.symm).hom hv)
  · intro hx Q hq _ hgen
    apply (hq.iff_support_of_semisimple (ss X)).mpr
    intro i hi
    refine (B).generated_subset (hq.isClosedSupport k ss) ?_ (hx i hi)
    intro j hj
    exact hgen j.rep ⟨inferInstance, (semisimple_commutator_test k ss S j).mpr hj⟩

/-- The categorical and based series have the same support at every step. -/
theorem semisimple_tensorUpperCentral_support (n : ℕ) :
    tensorUpperCentral (C := C) n = simpleSupport ((B).upperCentralSeries n) :=
  (B).tensorUpperCentral_support_of_adjoint (semisimple_adjointSubcategory_support k ss) n

/-- The two series reach the trivial term at exactly the same indices. -/
theorem semisimple_tensorUpperCentral_trivial_iff (n : ℕ) :
    (∀ X : C, tensorUpperCentral n X ↔ IsSumOfTensorUnits X) ↔
      (B).upperCentralSeries n = {i | (B).basis i = 1} := by
  have := RingCategory.simpleUnit (C := C) k
  refine (B).tensorUpperCentral_trivial_of_support ss (SimpleClass.repOfIso (𝟙_ C))
    ?_ n (semisimple_tensorUpperCentral_support k ss n)
  change compositionBasis k _ = _
  rw [compositionBasis_apply, of_iso (SimpleClass.repOfIso (𝟙_ C)), of_unit]

/-- EGNO 4.14.15. The categorical predicate only mentions finite sums of the
unit in the terminal term. It does not require a finite set of simples. -/
theorem semisimple_nilpotent_iff_basedRing :
    IsNilpotentFusion C ↔ (B).IsNilpotent := by
  constructor
  · rintro ⟨n, h⟩
    exact ⟨semisimpleBasedRingData_isUnital k ss, n,
      (semisimple_tensorUpperCentral_trivial_iff k ss n).mp h⟩
  · rintro ⟨_, n, h⟩
    exact ⟨n, (semisimple_tensorUpperCentral_trivial_iff k ss n).mpr h⟩

end CatLib
