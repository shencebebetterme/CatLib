/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 15:33:26 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.Dimension
public import CatLib.TensorCategory.ExactSequence.Dimension
public import CatLib.TensorCategory.ExactSequence.Kernel
public import CatLib.FusionCategory.Pointed.GroupSubcategory

/-! # Fusion subcategories and dimensions of equivariant kernels -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
section
variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    {P : ObjectProperty C} (h : IsTensorSubcategory P)

/-- A tensor subcategory of a fusion category inherits semisimplicity. -/
@[instance_reducible] def IsTensorSubcategory.fusionCategory : FusionCategory k P.FullSubcategory := by
  let := h.isMonoidal
  let := h.rigidCategory
  let := h.finiteTensorCategory k
  let := h.preservesFiniteColimits_ι
  let : IsFusionCategory k P.FullSubcategory := {
    semisimple := fun X => semisimple_of_split_sequences (fun S hs _ => by
      let := P.ι.projective_of_map_projective
        (projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) (P.ι.obj S.X₃))
      exact ⟨hs.splittingOfProjective⟩) (LocallyFinite.finite_length (k := k) X) }
  exact FusionCategory.ofExisting k _

end

namespace TensorExactSequence
variable (k : Type*) [Field k] [IsAlgClosed k] {B C D : Type*}
    [Category* B] [Category* C] [Category* D]
    [FusionCategory k B] [FusionCategory k C] [FusionCategory k D]
    {i : B ⥤ C} [i.Monoidal] [i.Additive] [i.Linear k] {F : C ⥤ D}
    [F.Monoidal] [F.Additive] [F.Linear k]

theorem fusion_iff [i.Full] (d : DominantBySubobjects F) (t : ∀ Y, tensorKernel F (i.obj Y)) :
    TensorExactSequence i F ↔ fusionGlobalFPDim (C := C) k =
      fusionGlobalFPDim (C := B) k * fusionGlobalFPDim (C := D) k := by
  let := isTensorFunctor_of_fusion k i
  let := isTensorFunctor_of_fusion k F
  have e := (tensorSequence_dimension k d t).2
  rw [finiteTensorGlobalFPDim_eq_fusionGlobalFPDim k,
    finiteTensorGlobalFPDim_eq_fusionGlobalFPDim k,
    finiteTensorGlobalFPDim_eq_fusionGlobalFPDim k] at e
  exact e

end TensorExactSequence

namespace EquivariantObject
variable (k : Type*) [Field k] [IsAlgClosed k] (G D : Type*) [Group G] [Fintype G]
    [NeZero (Fintype.card G : k)] [Category* D] [FusionCategory k D]
    [CategoricalGroupAction G D] [TensorGroupAction k G D]
local notation "U" => forget G D

omit [IsAlgClosed k] in
include k in
theorem kernel_sequence : TensorExactSequence (tensorKernel (U)).ι (U) := by
  apply TensorExactSequence.of_kernel
  · apply (IsNormalTensorFunctor.iff_left k (inductionAdjunction G D)).mpr
    exact ⟨Fintype.card G, ⟨biproduct.whiskerEquiv (Fintype.equivFin G)
      (fun g => ((𝟙_ (EquivariantObject G D)).u g).symm)⟩⟩
  · intro X
    exact ⟨(induction G D).obj X, inductionι G X, mono_of_mono_fac (inductionι_π G X)⟩

theorem kernel_dimension :
    letI := isTensorFunctor_of_fusion k (U)
    letI := (TensorFunctor.kernel k (U)).isMonoidal
    letI := (TensorFunctor.kernel k (U)).rigidCategory
    letI := (TensorFunctor.kernel k (U)).fusionCategory k
    fusionGlobalFPDim (C := (tensorKernel (U)).FullSubcategory) k = Fintype.card G := by
  let := isTensorFunctor_of_fusion k (U)
  let := (TensorFunctor.kernel k (U)).isMonoidal
  let := (TensorFunctor.kernel k (U)).rigidCategory
  let := (TensorFunctor.kernel k (U)).fusionCategory k
  have s := kernel_sequence k G D
  have e := (TensorExactSequence.fusion_iff k s.dominant s.trivial).mp s
  rw [globalFPDim k G D] at e
  have pos := QuasiTensorStructure.global_dimension_pos (D := D) k
  rw [finiteTensorGlobalFPDim_eq_fusionGlobalFPDim k] at pos
  exact mul_right_cancel₀ pos.ne' e.symm

end EquivariantObject
end CatLib
