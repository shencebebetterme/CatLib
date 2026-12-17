/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 08:34:09 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.ComplementaryRetracts
public import CatLib.FusionCategory.Dimension.ModuleCategory
public import CatLib.TensorCategory.Exactness.ProjectiveTensorPairing

/-! # FP dimensions of quotients in fusion categories

An epimorphism `X → Y` splits off its kernel, so its dimension defect is
`FPdim(X) − FPdim(Y) = FPdim(ker f)`.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]

/-- The zero object has `FPdim(X) = 0`. -/
theorem fusionFPDim_of_isZero {X : C} (h : IsZero X) : fusionFPDim k X = 0 := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  rw [fusionFPDim_sum_simples]
  apply Finset.sum_eq_zero
  intro i _
  let : Subsingleton (i.rep ⟶ X) := ⟨fun f g => h.eq_of_tgt f g⟩
  simp [Module.finrank_zero_of_subsingleton]

/-- For an epimorphism `f : X → Y` one has `FPdim(X) = FPdim(ker f) + FPdim(Y)`. -/
theorem fusionFPDim_kernel_add_of_epi {X Y : C} (f : X ⟶ Y) [Epi f] :
    fusionFPDim k X = fusionFPDim k (kernel f) + fusionFPDim k Y := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  let S := ShortComplex.kernelSequence f
  have ex : S.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact f)
    (inferInstanceAs (Mono (kernel.ι f))) (inferInstanceAs (Epi f))
  let : Projective S.X₃ := projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) _
  let s := ex.splittingOfProjective
  let b : BinaryBicone S.X₁ S.X₃ := ⟨S.X₂,s.r,S.g,S.f,s.s,s.f_r,S.zero,s.s_r,s.s_g⟩
  exact fusionFPDim_bicone k b s.id

/-- An epimorphism in a fusion category with equal FP dimensions at its
endpoints is invertible, since its kernel has FP dimension zero. -/
theorem isIso_of_epi_of_fusionFPDim {X Y : C} (f : X ⟶ Y) [Epi f]
    (h : fusionFPDim k X = fusionFPDim k Y) : IsIso f := by
  have eq := fusionFPDim_kernel_add_of_epi k f
  have z : IsZero (kernel f) := by
    by_contra n
    have pos := fusionFPDim_pos_of_nonzero k (kernel f) n
    linarith
  let := Preadditive.mono_of_isZero_kernel f z
  exact isIso_of_mono_of_epi f

end CatLib
