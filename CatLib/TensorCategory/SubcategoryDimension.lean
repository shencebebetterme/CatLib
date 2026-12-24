/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 10:25:17 +08:00
-/
module

public import CatLib.TensorCategory.FiniteSubcategory
public import CatLib.TensorCategory.InjectiveDimension

/-! # Strict monotonicity of dimension for full tensor subcategories -/

@[expose] public section
noncomputable section
namespace CatLib.IsTensorSubcategory
open CategoryTheory Limits MonoidalCategory FiniteTensorCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FiniteTensorCategory k C]
    {S R : ObjectProperty C} (h : IsTensorSubcategory S) (r : IsTensorSubcategory R)

/-- The intrinsic FP dimension of a full tensor subcategory. -/
def fpDimension : ℝ :=
  letI := h.finiteTensorCategory k
  globalFPDim k S.FullSubcategory

theorem fpDimension_congr (eq : S = R) : h.fpDimension k = r.fpDimension k := by subst R; rfl


theorem fpDimension_pos : 0 < h.fpDimension k := by
  let := h.finiteTensorCategory k
  exact QuasiTensorStructure.global_dimension_pos (D := S.FullSubcategory) k

omit [IsAlgClosed k] in
theorem inclusion_tensor (le : S ≤ R) :
    letI := h.isMonoidal
    letI := r.isMonoidal
    letI := h.finiteTensorCategory k
    letI := r.finiteTensorCategory k
    letI : (ObjectProperty.ιOfLE le).Additive := ⟨by intros; rfl⟩
    IsTensorFunctor k (ObjectProperty.ιOfLE le) := by
  let := h.isMonoidal
  let := r.isMonoidal
  let := h.finiteTensorCategory k
  let := r.finiteTensorCategory k
  let i := ObjectProperty.ιOfLE le
  let : i.Additive := ⟨by intros; rfl⟩
  let : i.Linear k := ⟨by intros; rfl⟩
  let : PreservesFiniteLimits (i ⋙ R.ι) := h.preservesFiniteLimits_ι
  let : PreservesFiniteColimits (i ⋙ R.ι) := h.preservesFiniteColimits_ι
  let := r.preservesFiniteLimits_ι
  let := r.preservesFiniteColimits_ι
  let := preservesFiniteLimits_of_reflects_of_preserves i R.ι
  let := preservesFiniteColimits_of_reflects_of_preserves i R.ι
  exact { exactSeq := fun _ t => t.map_of_exact _ }

theorem fpDimension_inclusion (le : S ≤ R) :
    h.fpDimension k ≤ r.fpDimension k ∧ (h.fpDimension k = r.fpDimension k ↔ S = R) := by
  let := h.isMonoidal
  let := r.isMonoidal
  let := h.finiteTensorCategory k
  let := r.finiteTensorCategory k
  let i := ObjectProperty.ιOfLE le
  let : i.Additive := ⟨by intros; rfl⟩
  let := h.inclusion_tensor k r le
  obtain ⟨a,b⟩ := IsTensorFunctor.injectiveDimension k i
  refine ⟨a,fun e => le_antisymm le ?_,fun eq => h.fpDimension_congr k r eq⟩
  let := b.mp e
  intro X hx
  let Y : R.FullSubcategory := ⟨X,hx⟩
  exact h.subquotient ⟨_,𝟙 _,(R.ι.mapIso (i.objObjPreimageIso Y)).hom,
    inferInstance,inferInstance⟩ (i.objPreimage Y).property

end CatLib.IsTensorSubcategory
