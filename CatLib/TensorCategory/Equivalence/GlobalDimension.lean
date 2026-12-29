/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:08:10 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.IntrinsicEquivalence
public import CatLib.FusionCategory.FusionChannels.TensorRecognition
public import CatLib.TensorCategory.Functor.Equivalence.Laws

/-! # Tensor equivalences preserve global dimension

The intrinsic dimension is independent of a choice of pivotal structure.
The tensor comparison also applies after forgetting pivotal compatibility.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [IsAlgClosed k]
  {C D : Type*} [Category* C] [FusionCategory k C] [Category* D] [FusionCategory k D]

theorem TensorCategory.IsTensorEquivalent.globalDim_eq (e : TensorCategory.IsTensorEquivalent k C D) :
    TensorCategory.globalDim k C = TensorCategory.globalDim k D := by
  obtain ⟨E,m,_,l⟩ := (TensorCategory.isTensorEquivalent_iff k C D).mp e
  exact FusionCategory.intrinsicDim_equivalence E

omit [IsAlgClosed k] in
theorem PivotallyEquivalent.tensor {p : PivotalStructure C} {q : PivotalStructure D}
    (e : PivotallyEquivalent k p q) : TensorCategory.IsTensorEquivalent k C D := by
  obtain ⟨E,l,m,_⟩ := e
  exact (TensorCategory.isTensorEquivalent_iff k C D).mpr
    ⟨E,m,Functor.additive_of_preserves_binary_products _,l⟩

/-- Pseudo-unitarity can be tested on the intrinsic dimension, independently
of the simple double-dual comparisons chosen to compute it. -/
theorem isPseudoUnitary_iff_globalDim (A : Type*) [Category* A] [FusionCategory ℂ A] :
    IsPseudoUnitary A ↔ TensorCategory.globalDim ℂ A = (fusionGlobalFPDim (C := A) ℂ : ℂ) := by
  constructor
  · rintro ⟨s,h⟩
    exact (FusionCategory.intrinsicDim_eq ℂ A s).trans h
  · intro h
    let s := FusionCenter.simpleDoubleDualIso (C := A) ℂ
    exact ⟨s,(FusionCategory.intrinsicDim_eq ℂ A s).symm.trans h⟩

end CatLib
