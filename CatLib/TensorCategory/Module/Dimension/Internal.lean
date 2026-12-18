/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 11:29:54 +08:00
-/
module

public import CatLib.TensorCategory.Module.Dimension.Weight
public import CatLib.TensorCategory.Module.InternalGenerator
public import CatLib.TensorCategory.Module.HopfBimoduleObject

/-! # Transitive actions of finite tensor categories are exact -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

namespace FiniteTensorCategory
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FiniteTensorCategory k C]

/-- The gap in the FP dimension inequality is the dimension of the cokernel
of the last arrow. -/
theorem fpDim_leftExact (S : ShortComplex C) (e : S.Exact) (m : Mono S.f) :
    fpDim k S.X₂ ≤ fpDim k S.X₁ + fpDim k S.X₃ ∧
    (fpDim k S.X₂ = fpDim k S.X₁ + fpDim k S.X₃ → Epi S.g) := by
  let f := cokernel.desc S.f S.g S.zero
  let : Mono f := e.mono_cokernelDesc
  have seq : (ShortComplex.mk _ _ (cokernel.condition S.f)).ShortExact :=
    { exact := ShortComplex.exact_cokernel _ }
  have eq : fpDim k S.X₂ = fpDim k S.X₁ + fpDim k (cokernel S.f) :=
    fpDim_shortExact k _ seq
  rw [eq]
  refine ⟨add_le_add le_rfl (fpDim_le_of_mono k f),fun h => ?_⟩
  let := isIso_of_mono_of_fpDim_eq k f (add_left_cancel h)
  rw [← cokernel.π_desc S.f S.g S.zero]
  exact epi_comp _ f

end FiniteTensorCategory

namespace ModuleWeight
open ModuleInternalHom

variable (k : Type*) [Field k] [IsAlgClosed k] {C M : Type*} [Category* C]
    [Category* M] [FiniteTensorCategory k C] [Abelian M] [Linear k M]
    [FiniteAbelianCategory k M] [MonoidalLeftAction C M] [LinearModuleCategory C M k]

variable {m : M} {H : M → C} (t : ∀ n, ModuleInternalHom C m n (H n))

omit [FiniteAbelianCategory k M] in
include t in
theorem internal : Subadditive k C (fun n => fpDim k (H n)) := by
  let := (actionAdjunction t).isRightAdjoint
  refine ⟨fun e => fpDim_iso k ((functor t).mapIso e),fun z =>
    (fpDim_eq_zero_iff k _).mpr ((functor t).map_isZero z),?_,?_⟩
  · intro S h
    let := h.mono_f
    exact (fpDim_leftExact k (S.map (functor t))
      (h.exact.map_of_mono_of_preservesKernel _ h.mono_f inferInstance)
      ((functor t).map_mono S.f)).1
  · intro X n
    exact (fpDim_iso k (lineator t X n).symm).trans (fpDim_tensor k X _)

omit [FiniteAbelianCategory k M] in
include t in
private theorem positive_of_separator [Projective m] (sep : IsSeparator m) :
    Positive k C (fun n => fpDim k (H n)) := by
  let := preservesFiniteColimits_of_projective t
  let := (actionAdjunction t).isRightAdjoint
  let := faithful_of_separator t sep
  refine { toSubadditive := internal k t, pos := ?_, add := ?_ }
  · intro n hn
    apply fpDim_of_nonzero k
    intro z
    apply hn
    apply (IsZero.iff_id_eq_zero n).mpr
    apply (functor t).map_injective
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero]
    exact (IsZero.iff_id_eq_zero _).mp z
  · intro S h
    exact fpDim_shortExact k (S.map (functor t)) (h.map_of_exact (functor t))

theorem exists_positive : ∃ d : M → ℝ, Positive k C d := by
  obtain ⟨p,hp,sep⟩ := FiniteAbelianCategory.exists_projective_separator (C := M) k
  choose U rep using fun n : M => exists_rep (C := C) k p n
  exact ⟨_,positive_of_separator k (fun n => (rep n).some) sep⟩

/-- Etingof–Gelaki, Theorem 2.9(ii), in orbit form. -/
theorem exact (tr : TransitiveAction C M) : IsExactModuleAction C M := by
  obtain ⟨d,b⟩ := exists_positive (C := C) (M := M) k
  choose U rep using fun m n : M => exists_rep (C := C) k m n
  let u := fun m n => (rep m n).some
  apply exactAction_of_internalHom_exact u
  intro m S h
  let := (actionAdjunction (u m)).isRightAdjoint
  let := h.mono_f
  have e := h.exact.map_of_mono_of_preservesKernel (functor (u m)) h.mono_f inferInstance
  have mono := (functor (u m)).map_mono S.f
  refine { exact := e, mono_f := mono, epi_g := (fpDim_leftExact k _ e mono).2 ?_ }
  obtain ⟨c,hc⟩ := proportional (internal k (u m)) b tr
  change fpDim k (U m S.X₂) = fpDim k (U m S.X₁) + fpDim k (U m S.X₃)
  simp only [hc,b.add S h,mul_add]

end ModuleWeight
end CatLib
