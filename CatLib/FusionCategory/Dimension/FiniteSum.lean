/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 02:11:56 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.ModuleCategory

/-! # Additivity of Frobenius–Perron dimension over finite families -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits
attribute [local instance] Abelian.hasFiniteBiproducts
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]

/-- FP dimension of a biproduct indexed by any finite type, independently of its universe. -/
theorem fusionFPDim_biproduct {J : Type*} [Fintype J] (V : J → C) :
    fusionFPDim k (⨁ V) = ∑ j, fusionFPDim k (V j) := by
  let e := (Fintype.equivFin J).symm
  let t : (⨁ (V ∘ e)) ≅ ⨁ V := biproduct.whiskerEquiv e fun _ => Iso.refl _
  rw [fusionFPDim_of_decomposition k t.symm]
  exact e.sum_comp (fun j => fusionFPDim k (V j))

end CatLib
