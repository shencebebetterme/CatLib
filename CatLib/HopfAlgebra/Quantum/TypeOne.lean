/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:52:20 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.IntegralLimits
public import CatLib.HopfAlgebra.Quantum.IntegralTensor
public import CatLib.HopfAlgebra.Quantum.WeightSmall
public import CatLib.TensorCategory.FiniteSubcategory

/-! # Type-one modules for the divided-power specialization

The prescribed integral toral characters cut out a full abelian rigid
tensor subcategory of the weight category. Its exact functor to finite
representations is fully faithful, even when different weights have the
same ordinary torus eigenvalues.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k ι : Type} [Field k] [CharZero k] (D : Datum k ι)

/-- The integral toral character condition as a property of graded objects. -/
def typeOne : ObjectProperty (WeightModule D) := WeightModule.HasIntegralWeights

/-- Finite type-one representations, retaining a choice of weight basis. -/
abbrev TypeOne := (typeOne D).FullSubcategory

namespace TypeOne
open WeightModule.HasIntegralWeights

theorem closed : IsTensorSubcategory (typeOne D) where
  unit := unit D
  sum V h := WeightModule.HasIntegralWeights.biproduct V h
  subquotient := by
    rintro X Y ⟨S,i,p,hi,hp⟩ hY
    exact of_epi (of_mono hY i) p
  tensor := WeightModule.HasIntegralWeights.tensor
  dual h := ⟨inverseDual h, dual h⟩

instance : (typeOne D).IsMonoidal := (closed D).isMonoidal
instance : Abelian (TypeOne D) := (closed D).abelian
instance : RigidCategory (TypeOne D) := (closed D).rigidCategory
instance : PreservesFiniteLimits (typeOne D).ι := (closed D).preservesFiniteLimits_ι
instance : PreservesFiniteColimits (typeOne D).ι := (closed D).preservesFiniteColimits_ι

instance : LocallyFinite k (TypeOne D) :=
  LocallyFinite.of_faithful_exact k (typeOne D).ι

instance : IsTensorCategory k (TypeOne D) where
  unit_scalars := (bijective_algebraMap_end_map_iff k (typeOne D).ι
    (typeOne D).fullyFaithfulι (𝟙_ (TypeOne D))).mp
      (IsTensorCategory.unit_scalars (k := k) (C := WeightModule D))

abbrev tensorCategory : TensorCategory k (TypeOne D) := TensorCategory.ofExisting k _

theorem inclusion_tensor : IsTensorFunctor k (typeOne D).ι where
  exactSeq _ hs := hs.map_of_exact _

/-- Forget the basis and the grading but retain the specialized action. -/
abbrev forget : TypeOne D ⥤ FiniteModuleRep k (Specialized D) :=
  (typeOne D).ι ⋙ WeightModule.forget D

omit [CharZero k] in
def fullyFaithful : (forget D).FullyFaithful where
  preimage {X Y} f := (typeOne D).homMk ⟨f, mem X.property Y.property f⟩
  map_preimage _ := rfl
  preimage_map _ := rfl

omit [CharZero k] in
instance : (forget D).Full := (fullyFaithful D).full

theorem forget_tensor : IsTensorFunctor k (forget D) where
  exactSeq _ hs := hs.map_of_exact _

theorem fiber : IsFiberFunctor k (forget D ⋙ FiniteModuleRep.forget k (Specialized D)) where
  faithful := inferInstance
  linear := inferInstance
  preservesFiniteLimits := inferInstance
  preservesFiniteColimits := inferInstance
  finite X := X.obj.obj.finite

end TypeOne
end CatLib.QuantumGroup.Lusztig
