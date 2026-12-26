/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 15:51:26 +08:00
-/
module

public import CatLib.TensorCategory.SimpleClassDuality
public import CatLib.TensorCategory.Braided.Fusion
public import CatLib.TensorCategory.UnitScalar
public import CatLib.FusionCategory.Dimension.FPCharacter
public import CatLib.TensorCategory.FrobeniusPerron
import CatLib.TensorCategory.FPdimValues

/-! # Frobenius–Perron dimensions in the two Grothendieck models

In a fusion category the supremum of nonnegative eigenvalues on the class
ring equals the spectral radius of the matrix on simple labels. The proof
uses positivity and the universal property of CatLib's Grothendieck ring.
-/

public section
namespace CatLib.QuantumTopology
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]

theorem fpDim (X : C) : CatLib.TensorCategory.FPdim X = fusionFPDim k X := by
  let := AdmitsFusion.ofExisting k C
  let χ : GrothendieckRing C →+* ℝ :=
    GrothendieckRing.lift CatLib.TensorCategory.FPdim CatLib.TensorCategory.FrobeniusPerron.FPdim_eq_of_iso
      (fun _ h => CatLib.TensorCategory.FrobeniusPerron.FPdim_shortExact k h) (CatLib.TensorCategory.FrobeniusPerron.FPdim_tensor k)
      (CatLib.TensorCategory.FrobeniusPerron.FPdim_unit k)
  have hχ (Y : C) : χ (GrothendieckRing.of Y) = CatLib.TensorCategory.FPdim Y :=
    GrothendieckRing.lift_of _ _ _ _ _ _
  rw [← hχ]
  exact fusionFPDim_unique k χ (fun i => (hχ i.rep).symm ▸ CatLib.TensorCategory.FrobeniusPerron.FPdim_nonneg i.rep) X

theorem fpDimCat (C : Type*) [Category* C] [FusionCategory k C] :
    letI := AdmitsFusion.ofExisting k C
    CatLib.TensorCategory.FPdimCat k C = fusionGlobalFPDim (C := C) k := by
  let := AdmitsFusion.ofExisting k C
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  rw [CatLib.TensorCategory.FPdimCat, finsum_eq_sum_of_fintype,
    fusionGlobalFPDim_numbering k (Equiv.refl (SimpleClass C))]
  exact Finset.sum_congr rfl fun i _ => by
    dsimp only [Equiv.refl_apply]
    rw [fpDim k]

end CatLib.QuantumTopology
