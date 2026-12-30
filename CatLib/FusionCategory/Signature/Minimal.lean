/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:33:34 +08:00
-/
module

public import CatLib.FusionCategory.Witt.LocalRepresentative
public import CatLib.FusionCategory.Signature.WittCharge
public import CatLib.FusionCategory.Dimension.PositiveRibbon

/-! # Testing positivity of a Witt class on its minimal representative

The subgroup `Signature.unitary` uses pseudo-unitary representatives.
Its membership criterion asks for the positive ribbon on a single local
category, even when the ambient category lacks a positive ribbon.
-/

@[expose] public section
noncomputable section
namespace CatLib.NondegenerateBraidedFusion
open CategoryTheory MonoidalCategory CondensableAlgebraClass TensorCategory FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable (X : NondegenerateBraidedFusion ℂ)

theorem wittClass_mem_unitary (p : IsPseudoUnitary X.C) :
    X.wittClass ∈ Signature.unitary := by
  obtain ⟨M,⟨E⟩⟩ := X.exists_wittModel
  exact ⟨M,(X.wittClass_eq (M := M) E).symm,
    ((isBraidedEquivalent_iff_nonempty ℂ M.C X.C).mpr ⟨E⟩).isTensorEquivalent.pseudoUnitary_iff.mpr p⟩

theorem wittClass_mem_unitary_iff (a : IsCompletelyAnisotropic ℂ X.C) :
    X.wittClass ∈ Signature.unitary ↔ IsPseudoUnitary X.C := by
  refine ⟨fun h => ?_,X.wittClass_mem_unitary⟩
  obtain ⟨M,⟨E⟩,p⟩ := (X.exists_representative_iff a (fun M => IsPseudoUnitary M.C)
    (fun _ q A _ h _ => LocalModules.pseudoUnitary A h q)).mp h
  exact ((isBraidedEquivalent_iff_nonempty ℂ M.C X.C).mpr ⟨E⟩).isTensorEquivalent.pseudoUnitary_iff.mp p

theorem wittClass_mem_unitary_iff_exists_local :
    X.wittClass ∈ Signature.unitary ↔
      ∃ (A : X.C) (_ : MonObj A) (h : IsConnectedEtaleAlgebraObject ℂ A),
        IsPseudoUnitary (X.localModel h).C := by
  constructor
  · intro p
    obtain ⟨A,i,h,m⟩ := X.exists_maximal
    refine ⟨A,i,h,?_⟩
    exact ((X.localModel h).wittClass_mem_unitary_iff
      (X.localModel_anisotropic h m)).mp (by rwa [X.wittClass_localModel h])
  · rintro ⟨A,i,h,p⟩
    rw [← X.wittClass_localModel h]
    exact (X.localModel h).wittClass_mem_unitary p

variable {A : X.C} [MonObj A] (h : IsConnectedEtaleAlgebraObject ℂ A)
    (m : IsMax (of h))
include m

theorem wittClass_mem_unitary_iff_local :
    X.wittClass ∈ Signature.unitary ↔ IsPseudoUnitary (X.localModel h).C := by
  rw [← X.wittClass_localModel h]
  exact (X.localModel h).wittClass_mem_unitary_iff (X.localModel_anisotropic h m)

theorem wittClass_mem_unitary_iff_local_ribbon :
    X.wittClass ∈ Signature.unitary ↔
      ∃! r : RibbonStructure (X.localModel h).C, PositiveRibbon r :=
  (X.wittClass_mem_unitary_iff_local h m).trans pseudoUnitary_iff_existsUnique_positiveRibbon

end CatLib.NondegenerateBraidedFusion
