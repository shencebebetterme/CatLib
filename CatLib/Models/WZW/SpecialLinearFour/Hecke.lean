/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:49:58 +08:00
-/
module

public import CatLib.BraidGroup.Hecke.TensorPower
public import CatLib.Models.WZW.SpecialLinearFour.Spectrum

/-! # The Hecke action on powers of the vector in the A₃ model -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.SpecialLinearFour.Spin
open CategoryTheory MonoidalCategory

/-- Every tensor power of the vector object carries the Hecke action
with coefficients given by the two braiding eigenvalues. -/
def vectorHeckeAction (n : ℕ) : HeckeAlgebra ℂ δ κ n →ₐ[ℂ]
    End (InvolutiveCrossing.power (tensorRight V) (𝟙_ S) n) :=
  ArtinBraid.heckeAction skein (𝟙_ S) n

@[simp] theorem vectorHeckeAction_T (n : ℕ) (i : Fin (n - 1)) :
    (vectorHeckeAction n (HeckeAlgebra.T δ κ i)).asHom =
      (ArtinBraid.crossing V (𝟙_ S) n i).hom :=
  ArtinBraid.heckeAction_T skein (𝟙_ S) n i

end CatLib.WZW.SpecialLinearFour.Spin
