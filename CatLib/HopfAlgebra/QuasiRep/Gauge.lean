/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:42:48 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiRep.GaugeAssociator
public import CatLib.TensorCategory.Reconstruction.Quasi.Equivalence

/-! # Gauge-equivalent quasi-bialgebras have equivalent representation categories

Restriction along the algebra isomorphism preserves the underlying vector
spaces and maps. Its tensor comparison is the action of the gauge tensor.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuasiBialgebra.GaugeEquiv

open CategoryTheory MonoidalCategory FiniteModuleRep
open scoped TensorProduct
universe u v w
variable {k : Type u} {A : Type v} {B : Type w} [Field k]
  [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {Q : QuasiBialgebra k A} {R : QuasiBialgebra k B} (E : Q.GaugeEquiv R)

set_option backward.isDefEq.respectTransparency false

local notation "F" => restrict k E.e.toAlgHom
local notation "J" => E.twist.J.val

/-- Restriction of scalars along a gauge equivalence is strong monoidal. -/
@[instance_reducible] def restrictMonoidal :
    letI := Q.monoidalCategory
    letI := R.monoidalCategory
    (F).Monoidal := by
  letI := Q.monoidalCategory
  letI := R.monoidalCategory
  exact Functor.CoreMonoidal.toMonoidal {
    εIso := E.restrictUnitIso
    μIso := E.restrictTensorIso
    μIso_hom_natural_left := fun f Y => E.restrictTensorIso_naturality f (𝟙 Y)
    μIso_hom_natural_right := fun X g => E.restrictTensorIso_naturality (𝟙 X) g
    associativity := fun X Y Z =>
      hom_ext (ModuleCat.hom_ext (LinearMap.ext (E.tensorator_associativity X Y Z)))
    left_unitality := by
      intro X
      refine hom_ext (ModuleCat.hom_ext (TensorProduct.ext' fun (r : k) (x : X.V) => ?_))
      change TensorProduct.lid k X.V (r ⊗ₜ[k] x) =
        TensorProduct.lid k X.V (R.unit.tensorAction X J (r ⊗ₜ[k] x))
      rw [E.tensorator_unit_left]
      rfl
    right_unitality := by
      intro X
      refine hom_ext (ModuleCat.hom_ext (TensorProduct.ext' fun (x : X.V) (r : k) => ?_))
      change TensorProduct.rid k X.V (x ⊗ₜ[k] r) =
        TensorProduct.rid k X.V (X.tensorAction R.unit J (x ⊗ₜ[k] r))
      rw [E.tensorator_unit_right]
      rfl }

include E in
/-- EGNO 5.12.7. Gauge-equivalent quasi-bialgebras give equivalent pairs of a
representation category and its forgetful functor, contravariantly by restriction.
This direction does not need finite-dimensional algebras. -/
theorem quasiFiberEquivalent :
    letI := Q.monoidalCategory
    letI := R.monoidalCategory
    QuasiFiberEquivalent k (forget k B) (forget k A) := by
  let := Q.monoidalCategory
  let := R.monoidalCategory
  exact ⟨restrictEquivalence k E.e, inferInstanceAs ((F).Linear k),
    ⟨E.restrictMonoidal⟩, ⟨Iso.refl (forget k B)⟩⟩

end CatLib.QuasiBialgebra.GaugeEquiv
