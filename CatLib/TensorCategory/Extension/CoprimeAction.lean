/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:19:58 +08:00
-/
module

public import CatLib.GroupTheory.CoprimeCohomology
public import CatLib.TensorCategory.Extension.LiftClasses

/-! # Coherent lifts of coprime braided actions

For a fixed action on equivalence classes the third and second cohomology
groups control existence and uniqueness, respectively. The argument uses
only the order of the tensor automorphism group of the identity.
-/

@[expose] public section
noncomputable section
namespace CatLib.BraidedAutEquivClass
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
universe u v

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [Preadditive C] [Linear k C]
    {G : Type (max u v)} [Group G] [Finite G] (ρ : G →* BraidedAutEquivClass k C)
    (cop : Nat.Coprime (Nat.card G) (Nat.card (TensorIdentityAut C)))

include cop in
theorem cohomology_subsingleton_of_coprime (n : ℕ) :
    Subsingleton (groupCohomology (twistedCoefficients (coefficients ρ)) (n+1)) :=
  ModuleCat.subsingleton_of_isZero
    (cohomology_isZero_of_coprime (twistedCoefficients (coefficients ρ)) cop n)

include cop in
theorem lift_of_coprime : Nonempty (Lift ρ) :=
  (obstruction₃_eq_zero_iff_lift ρ).mp
    ((cohomology_subsingleton_of_coprime ρ cop 2).elim _ _)

include cop in
/-- Any two coherent lifts of this same class homomorphism are isomorphic. -/
theorem unique_lift_of_coprime : Nonempty (Unique (LiftClasses ρ)) := by
  obtain ⟨L⟩ := lift_of_coprime ρ cop
  have := cohomology_subsingleton_of_coprime ρ cop 1
  have := L.classification.injective.subsingleton
  exact ⟨uniqueOfSubsingleton (Quotient.mk _ L)⟩

end CatLib.BraidedAutEquivClass
