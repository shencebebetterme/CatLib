/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:11:25 +08:00
-/
module

public import CatLib.TensorCategory.Equivalence.GlobalDimension
public import CatLib.FusionCategory.Dimension.TensorAdjunction

/-! # Pseudo-unitarity under tensor equivalence -/

@[expose] public section
namespace CatLib
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

/-- Tensor equivalence preserves both terms of the pseudo-unitarity criterion. -/
theorem TensorCategory.IsTensorEquivalent.pseudoUnitary_iff {C D : Type*}
    [Category* C] [FusionCategory ℂ C] [Category* D] [FusionCategory ℂ D]
    (e : TensorCategory.IsTensorEquivalent ℂ C D) : IsPseudoUnitary C ↔ IsPseudoUnitary D := by
  obtain ⟨E,m,a,l⟩ := (TensorCategory.isTensorEquivalent_iff ℂ C D).mp e
  rw [isPseudoUnitary_iff_globalDim, isPseudoUnitary_iff_globalDim, e.globalDim_eq,
    fusionGlobalFPDim_equivalence ℂ E]

/-- Pseudo-unitarity is intrinsic under linear monoidal equivalence. -/
theorem IsPseudoUnitary.of_equivalence {C D : Type*} [Category* C] [Category* D]
    [FusionCategory ℂ C] [FusionCategory ℂ D] (e : C ≌ D) [e.functor.Monoidal]
    [e.functor.Additive] [e.functor.Linear ℂ] (h : IsPseudoUnitary D) : IsPseudoUnitary C :=
  ((TensorCategory.isTensorEquivalent_iff ℂ C D).mpr
    ⟨e,inferInstance,inferInstance,inferInstance⟩).pseudoUnitary_iff.mpr h

end CatLib
