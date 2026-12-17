/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:37:51 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.Gap
public import CatLib.FusionCategory.NondegenerateImage
public import CatLib.FusionCategory.Dimension.NondegenerateCentralizer
public import CatLib.TensorCategory.Classification

/-! # Recognizing Lagrangian subcategories by dimension

In a nondegenerate braided fusion category a symmetric fusion subcategory
of square-root Frobenius–Perron dimension is its own Müger centralizer.
This is the dimension argument in EGNO, Proposition 9.13.5.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionImage
open CategoryTheory MonoidalCategory Limits
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] {A C : Type*}
  [Category* A] [Category* C] [FusionCategory k A] [SymmetricCategory A]
  [BraidedFusionCategory k C] [Fintype (SimpleClass A)] [Fintype (SimpleClass C)]
  (F : A ⥤ C) [F.Braided] [F.Additive] [F.Linear k] (ff : F.FullyFaithful)

include ff in
/-- A symmetric fusion subcategory occupies its entire centralizer if their
dimensions agree by the Müger dimension formula. -/
theorem essImage_eq_centralizer_of_dim_sq (nd : IsMugerNondegenerate C)
    (dim : fusionGlobalFPDim (C := C) k = fusionGlobalFPDim (C := A) k ^ 2) :
    F.essImage = braidedCentralizer F.essImage := by
  let S := classes k F ff
  have image_eq : S.property = F.essImage := funext fun X => propext (property k F ff X)
  let := ff.faithful
  have incl : S ≤ S.centralizer := by
    intro i hi
    apply (S.centralizer.simple_rep i).mp
    rw [ClosedSimpleClasses.centralizer, centralizerClasses_property, image_eq]
    obtain ⟨X, ⟨e⟩⟩ := (property k F ff _).mp ((S.simple_rep i).mpr hi)
    rintro Z ⟨Y, ⟨f⟩⟩
    have h := (centralizes_map_iff F X Y).mpr (centralizes_of_symmetric X Y)
    exact ((h.of_mono_right f.inv).symm.of_mono_right e.inv).symm
  have mul := S.fpDim_mul_centralizer_of_ambient_nondegenerate nd
  rw [dim, ← fpDim k F ff, pow_two] at mul
  have pos : 0 < S.fpDim := (fpDim k F ff).symm ▸ lt_of_lt_of_le zero_lt_one (one_le_fusionGlobalFPDim k A)
  have eqDim : S.centralizer.fpDim = S.fpDim := mul_left_cancel₀ pos.ne' mul
  have eqClasses : S = S.centralizer := by
    by_contra h
    exact (ClosedSimpleClasses.strictMono_fpDim (lt_of_le_of_ne incl h)).ne eqDim.symm
  calc
    F.essImage = S.property := image_eq.symm
    _ = S.centralizer.property := congrArg ClosedSimpleClasses.property eqClasses
    _ = braidedCentralizer S.property := centralizerClasses_property k _
    _ = braidedCentralizer F.essImage := congrArg braidedCentralizer image_eq

include ff in
/-- The converse dimension test follows directly from the centralizer
formula for a self-centralizing essential image. -/
theorem globalFPDim_sq_of_selfCentralizing (nd : IsMugerNondegenerate C)
    (self : F.essImage = braidedCentralizer F.essImage) :
    fusionGlobalFPDim (C := A) k ^ 2 = fusionGlobalFPDim (C := C) k := by
  let S := classes k F ff
  have image_eq : S.property = F.essImage := funext fun X => propext (property k F ff X)
  have central : S.centralizer = S := by
    apply SetLike.ext
    intro i
    change S.centralizer.mem i ↔ S.mem i
    rw [← S.centralizer.simple_rep, ← S.simple_rep, ClosedSimpleClasses.centralizer,
      centralizerClasses_property, image_eq, ← self]
  have dim := S.fpDim_mul_centralizer_of_ambient_nondegenerate nd
  rwa [central, ← pow_two, fpDim k F ff] at dim

omit [F.Linear k] in
include ff in
/-- The dimension test for a Tannakian embedding, expressed using EGNO's
self-centralizing definition of a Lagrangian subcategory. -/
theorem isLagrangianEmbedding_of_dim_sq [IsTensorFunctor k F] [F.Full]
    (tan : IsTannakian k A) (nd : IsMugerNondegenerate C)
    (dim : fusionGlobalFPDim (C := C) k = fusionGlobalFPDim (C := A) k ^ 2) :
    IsLagrangianEmbedding k C F :=
  ⟨tan, essImage_eq_centralizer_of_dim_sq k F ff nd dim⟩

end CatLib.FusionImage
