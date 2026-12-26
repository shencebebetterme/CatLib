/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 15:51:26 +08:00
-/
module

public import CatLib.QuantumTopology.Fusion
public import CatLib.FusionCategory.Dimension.FPCharacter
public import Canon.TensorCat.FPdim
import Canon.Lemmas.TensorCat.FPdimValues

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

theorem fpDim (X : C) : TensorCat.FPdim X = fusionFPDim k X := by
  let := isFusion k C
  let χ : GrothendieckRing C →+* ℝ :=
    GrothendieckRing.lift TensorCat.FPdim TensorCat.FrobeniusPerron.FPdim_eq_of_iso
      (fun _ h => TensorCat.FrobeniusPerron.FPdim_shortExact k h) (TensorCat.FrobeniusPerron.FPdim_tensor k)
      (TensorCat.FrobeniusPerron.FPdim_unit k)
  have hχ (Y : C) : χ (GrothendieckRing.of Y) = TensorCat.FPdim Y :=
    GrothendieckRing.lift_of _ _ _ _ _ _
  rw [← hχ]
  exact fusionFPDim_unique k χ (fun i => (hχ i.rep).symm ▸ TensorCat.FrobeniusPerron.FPdim_nonneg i.rep) X

theorem fpDimCat (C : Type*) [Category* C] [FusionCategory k C] :
    letI := isFusion k C
    TensorCat.FPdimCat k C = fusionGlobalFPDim (C := C) k := by
  let := isFusion k C
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  let := Fintype.ofEquiv _ (labels C)
  rw [TensorCat.FPdimCat, finsum_eq_sum_of_fintype,
    fusionGlobalFPDim_numbering k (Equiv.refl (SimpleClass C))]
  symm
  exact Fintype.sum_equiv (labels C) _ _ fun i => by
    dsimp only [Equiv.refl_apply]
    rw [TensorCat.FrobeniusPerron.FPdim_eq_of_iso (labelIso C i), fpDim k]

end CatLib.QuantumTopology
