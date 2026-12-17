/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 23:37:02 +08:00
-/
module

public import CatLib.HopfAlgebra.Coalgebra
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct

/-! # Bijectivity of the tensor product antipode (EGNO 5.3.19) -/

@[expose] public section
open HopfAlgebra TensorProduct

namespace CatLib

/-- Mathlib supplies the tensor product bialgebra and antipode. The extra
bijectivity required by EGNO follows by tensoring the two linear equivalences. -/
theorem HasBijectiveAntipode.tensorProduct {k A B : Type*} [Field k] [Ring A] [Ring B]
    [HopfAlgebra k A] [HopfAlgebra k B]
    (hA : HasBijectiveAntipode k A) (hB : HasBijectiveAntipode k B) :
    HasBijectiveAntipode k (A ⊗[k] B) := by
  let e := TensorProduct.congr (LinearEquiv.ofBijective (antipode k (A := A)) hA)
    (LinearEquiv.ofBijective (antipode k (A := B)) hB)
  have h : antipode k (A := A ⊗[k] B) = e.toLinearMap := by
    ext x y
    rfl
  rw [HasBijectiveAntipode, h]
  exact e.bijective

end CatLib
