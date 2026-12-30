/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:27:11 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Extension
public import CatLib.FusionCategory.Grading.PseudoUnitary

/-! # Index two and pseudo-unitarity of minimal extensions

Both extending by super vector spaces and taking a minimal extension
double the Frobenius–Perron dimension. The embedded subcategory detects
pseudo-unitarity in either construction.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts DeligneTensorProduct.fusionProductCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

/-- Minimal modular extensions double the intrinsic dimension. -/
theorem SuperWitt.IsMinimalExtension.globalDim_eq {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {B : SuperWitt.Model k} {X : Witt.Model k}
    {i : LinearBraidedEmbedding k B.C X.C} (h : SuperWitt.IsMinimalExtension B X i) :
    TensorCategory.globalDim k X.C = 2 * TensorCategory.globalDim k B.C :=
  FusionImage.globalDim_of_index_two i.F i.ff ((SuperWitt.isMinimalExtension_iff i).mp h).symm

theorem Fermionic.Extends.globalDim_eq {B : SuperWitt.Model ℂ} {X : Witt.Model ℂ}
    (e : Fermionic.Extends B X) :
    TensorCategory.globalDim ℂ X.C = 2 * TensorCategory.globalDim ℂ B.C :=
  e.elim fun _ h => h.globalDim_eq

/-- Every minimal extension detects pseudo-unitarity of its base. -/
theorem Fermionic.Extends.pseudoUnitary_iff {B : SuperWitt.Model ℂ} {X : Witt.Model ℂ}
    (e : Fermionic.Extends B X) : IsPseudoUnitary X.C ↔ IsPseudoUnitary B.C := by
  obtain ⟨i,h⟩ := e
  exact FusionImage.pseudoUnitary_iff_of_index_two i.F i.ff
    ((SuperWitt.isMinimalExtension_iff i).mp h).symm

theorem Witt.Model.tensorSVec_pseudoUnitary_iff (X : Witt.Model ℂ) :
    IsPseudoUnitary X.tensorSVec.C ↔ IsPseudoUnitary X.C :=
  FusionImage.pseudoUnitary_iff_of_index_two X.tensorSVecInclusion.F X.tensorSVecInclusion.ff
    (X.tensorSVec_fpDim.trans (mul_comm _ _))

end CatLib
