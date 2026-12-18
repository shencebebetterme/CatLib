/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 09:58:57 +08:00
-/
module

public import CatLib.TensorCategory.Deequivariantization.Fusion
public import CatLib.TensorCategory.ExactSequence.Kernel
public import CatLib.TensorCategory.RightExactTensorFunctor
public import CatLib.CategoryTheory.Abelian.TensorCoefficient

/-! # Tensor categories from connected commutative central algebras -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category
open scoped CentralMonObj
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
namespace CentralMonObj
variable (k : Type*) [Field k] {C : Type*} [Category* C] [TensorCategory k C]
    (A : C) [MonObj A] [CentralMonObj A]
local notation "T" => rightModuleMonad A
local notation "J" => Monad.free (T)

/-- Semisimplicity of the algebra in the sense of Bruguières and Natale. -/
def FreeRetracts : Prop := ∀ M : RightModules A, ∃ X : C, Nonempty (Retract M ((J).obj X))

@[instance_reducible] def rigidOfRetracts (s : FreeRetracts k A) :
    RigidCategory (RightModules A) where
  rightDual M := by
    let X := (s M).choose
    let : HasRightDual ((J).obj X) :=
      { rightDual := (J).obj (Xᘁ), exact := mapExactPairing (J) X (Xᘁ) }
    exact RetractDuality.rightDual (s M).choose_spec.some
  leftDual M := by
    let X := (s M).choose
    let : HasLeftDual ((J).obj X) :=
      { leftDual := (J).obj (ᘁX), exact := mapExactPairing (J) (ᘁX) X }
    exact RetractDuality.leftDual (s M).choose_spec.some

variable [RigidCategory (RightModules A)] (h : Module.finrank k (𝟙_ C ⟶ A) = 1)

abbrev tensorOfConnected : TensorCategory k (RightModules A) := by
  let := monoidalPreadditive A
  let := monoidalLinear k A
  let : LocallyFinite k (RightModules A) :=
    { hom_finite := fun _ _ =>
        FiniteDimensional.of_injective ((T).forget.mapLinearMap k) (T).forget.map_injective
      finite_length := HasFiniteLength.of_faithful_exact k (T).forget }
  let : IsMultitensorCategory k (RightModules A) := {}
  let I := 𝟙_ (RightModules A)
  have dim : Module.finrank k (End I) = 1 :=
    End.linearEquiv.finrank_eq.trans ((RightModules.regularEndLinearEquiv k A).finrank_eq.trans h)
  let : FiniteDimensional k (End I) := FiniteDimensional.of_finrank_pos (by omega)
  let : Nontrivial (End I) := (Module.finrank_pos_iff (R := k)).mp (by omega)
  let : IsTensorCategory k (RightModules A) := {
    unit_scalars := ⟨(algebraMap k (End I)).injective,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := Algebra.linearMap k (End I))
        (by rw [Module.finrank_self, dim])).mp (algebraMap k (End I)).injective⟩ }
  exact TensorCategory.ofExisting k _

include h in
theorem free_dominant : DominantBySubobjects (J) := by
  let := tensorOfConnected k A h
  exact (DominantBySubobjects.iff_right k (T).adj).mpr inferInstance

include h in
theorem free_tensor : IsTensorFunctor k (J) := by
  let := monoidalPreadditive A
  let := monoidalLinear k A
  let : TensorCategory k (T).Algebra := tensorOfConnected k A h
  let := (T).adj.isLeftAdjoint
  let := linear_of_right_adjoint k (T).adj
  let : Simple (𝟙_ C) := RingCategory.simpleUnit k
  let : Simple (𝟙_ (T).Algebra) := RingCategory.simpleUnit k
  exact isTensorFunctor_of_rightExactMonoidal k (J) (Simple.not_isZero _)

end CentralMonObj
end CatLib
