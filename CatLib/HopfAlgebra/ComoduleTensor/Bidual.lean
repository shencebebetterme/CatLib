/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:54:15 +08:00
-/
module

public import CatLib.HopfAlgebra.ComoduleTensor.DualOf
public import CatLib.HopfAlgebra.ComoduleTensor.Colinear

/-! # The bidual of a right comodule

Transposing twice with mutually inverse anti-coalgebra maps gives the
original coaction. A linear equivalence with the dual is included explicitly,
so the argument also applies to bundled comodules.
-/

@[expose] public section
noncomputable section
namespace CatLib.RightCoaction

open finiteRational Module
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable {k H V W : Type*} [Field k] [AddCommGroup H] [Module k H] [Coalgebra k H]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    {ρ : RightCoaction k H V} {σ : RightCoaction k H W}
    {s t : H →ₗ[k] H}
    {hs : ∀ a, Coalgebra.comul (R := k) (s a) =
      TensorProduct.map s s (TensorProduct.comm k H H (Coalgebra.comul (R := k) a))}
    {hc : ∀ a, Coalgebra.counit (R := k) (s a) = Coalgebra.counit (R := k) a}
    {ht : ∀ a, Coalgebra.comul (R := k) (t a) =
      TensorProduct.map t t (TensorProduct.comm k H H (Coalgebra.comul (R := k) a))}
    {hd : ∀ a, Coalgebra.counit (R := k) (t a) = Coalgebra.counit (R := k) a}

/-- Evaluating against a duality is colinear when the second transpose
cancels the twist of the first. -/
theorem bidual_colinear (e : W ≃ₗ[k] Dual k V)
    (he : IsColinear σ (ρ.dualOf s hs hc) e.toLinearMap) (h : Function.LeftInverse t s) :
    IsColinear ρ (σ.dualOf t ht hd) ((Module.evalEquiv k V).trans e.dualMap).toLinearMap := by
  intro x
  apply contract_ext (k := k) (V := Dual k W) (C := H)
  intro f
  rw [contract_rTensor]
  apply LinearMap.ext
  intro w
  rw [contract_dualOf]
  change e w (contract V f (ρ.coact x)) =
    e.toLinearMap (contract W (f ∘ₗ t) (σ.coact w)) x
  rw [← contract_rTensor (f ∘ₗ t) e.toLinearMap, he w, contract_dualOf]
  have eq : (f ∘ₗ t) ∘ₗ s = f := LinearMap.ext fun a => congrArg f (h a)
  rw [eq]
  rfl

end CatLib.RightCoaction
