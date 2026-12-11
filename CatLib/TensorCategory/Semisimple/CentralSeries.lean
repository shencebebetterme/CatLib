module

public import CatLib.TensorCategory.Semisimple.GradingSupport

/-! # The upper central series in arbitrary semisimple rank

EGNO 4.14.12–15. The argument comparing the series is independent of the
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
