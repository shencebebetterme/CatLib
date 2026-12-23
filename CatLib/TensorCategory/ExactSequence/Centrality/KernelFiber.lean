/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 14:30:46 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Induced
public import CatLib.CategoryTheory.Abelian.FiniteLength

/-! # The finite kernel of a normal tensor functor with left adjoint -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
namespace IsTensorSubcategory

variable (k : Type*) [Field k] {D : Type*} [Category* D] [TensorCategory k D]
    {P : ObjectProperty D} (h : IsTensorSubcategory P)
include h

/-- Tensor subcategories inherit local finiteness via the inclusion. -/
@[instance_reducible] def tensorCategory : TensorCategory k P.FullSubcategory := by
  let := h.isMonoidal
  let := h.abelian
  let := h.rigidCategory
  have := h.preservesFiniteLimits_ι
  have := h.preservesFiniteColimits_ι
  let : LocallyFinite k P.FullSubcategory := {
    hom_finite := fun X Y => FiniteDimensional.of_injective
      (P.ι.mapLinearMap k (X := X) (Y := Y)) P.ι.map_injective
    finite_length := HasFiniteLength.of_faithful_exact k P.ι }
  let : IsMultitensorCategory k P.FullSubcategory := {}
  let : IsTensorCategory k P.FullSubcategory := {
    unit_scalars := (bijective_algebraMap_end_map_iff k P.ι P.fullyFaithfulι
      (𝟙_ P.FullSubcategory)).mp (IsTensorCategory.unit_scalars (k := k) (C := D)) }
  exact TensorCategory.ofExisting k _

theorem tensor_inclusion :
    letI := h.isMonoidal
    letI := h.tensorCategory k
    IsTensorFunctor k P.ι := by
  have := h.isMonoidal
  let := h.tensorCategory k
  have := h.preservesFiniteLimits_ι
  have := h.preservesFiniteColimits_ι
  exact { exactSeq := fun _ hs => hs.map_of_exact _ }

end IsTensorSubcategory

namespace TensorFunctor
universe u
variable (k : Type u) [Field k] {C : Type (u+1)} {D : Type*} [Category.{u} C] [Category* D]
    [TensorCategory k C] [TensorCategory k D] {F : C ⥤ D}
    [F.Additive] [F.Monoidal] [IsTensorFunctor k F] {L : D ⥤ C}
    (a : L ⊣ F) (n : IsNormalTensorFunctor F) (d : DominantBySubobjects F)

include a n d in
theorem finite_kernel :
    letI := (kernel k F).tensorCategory k
    FiniteAbelianCategory k (tensorKernel F).FullSubcategory := by
  let := (kernel k F).isMonoidal
  let := (kernel k F).tensorCategory k
  let := (kernel k F).tensor_inclusion k
  exact (TensorExactSequence.of_kernel n d).finiteKernel k a

/-- The induced Hopf algebra computed using the entire kernel. -/
abbrev kernelHopf : BijectiveHopfAlgebra k := by
  let := (kernel k F).isMonoidal
  let := (kernel k F).tensorCategory k
  let := finite_kernel k a n d
  let : FiniteTensorCategory k (tensorKernel F).FullSubcategory := { }
  let := (kernel k F).tensor_inclusion k
  exact (TensorExactSequence.of_kernel n d).induced k

end TensorFunctor
end CatLib
