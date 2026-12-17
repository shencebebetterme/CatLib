/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:14:18 +08:00
-/
module

public import CatLib.Modular.WZW.ExceptionalPair
public import CatLib.HopfAlgebra.Quantum.EndNode

/-! # The third E₇ fundamental weight

The adjoint weight is the end node numbered zero. Applying the
two-term exterior tensor at that node gives the neighboring weight,
numbered two.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open QuantumGroup QuantumGroup.Lusztig
open scoped Classical
set_option backward.isDefEq.respectTransparency false

theorem realizable_E₇_two {k : ℕ} (hk : 1 ≤ k) :
    Realizable (E₇.quantumDatum k) (Pi.single 2 1) := by
  obtain ⟨X,x,hx,h⟩ := adjoint_E₇ hk
  refine ⟨_, _, hx.endNode h _ ?_⟩
  funext j
  change fundamentalDegree (0 : Fin 7) j +
    (fundamentalDegree (0 : Fin 7) j + (1 : ℤ) * -CartanMatrix.E 7 0 j) =
      ((Pi.single (2 : Fin 7) 1 : Fin 7 → ℕ) j : ℤ)
  revert j
  decide

end CatLib.WZW.DynkinType
