/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:04:41 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.WeylFactors
public import CatLib.HopfAlgebra.Quantum.WeylCoboundary

/-! # Weyl coboundary formula for the ordered product -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.WeightModule.Weyl
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type} [Field k] [CharZero k] {D : Datum k ι}
  {X Y : WeightModule D} (hX : X.HasIntegralWeights) (hY : Y.HasIntegralWeights)

/-- The ordered product takes the tensor representation of the word
to the tensor of the individual representations of the word. -/
theorem factors_word (l : List ι) (v : X.obj.V ⊗[k] Y.obj.V) :
    factors X Y hX hY l (word (X.tensor Y) (hX.tensor hY) l v) =
      tensorWord X Y hX hY l v :=
  factors_word_of_coboundary X Y hX hY (fun i => coboundary i hX hY) l v

theorem factors_eq (l : List ι) :
    factors X Y hX hY l =
      (word (X.tensor Y) (hX.tensor hY) l).symm.trans (tensorWord X Y hX hY l) := by
  apply LinearEquiv.ext
  intro v
  obtain ⟨w,rfl⟩ := (word (X.tensor Y) (hX.tensor hY) l).surjective v
  exact (factors_word hX hY l w).trans (congrArg (tensorWord X Y hX hY l)
    ((word (X.tensor Y) (hX.tensor hY) l).symm_apply_apply w).symm)

theorem factors_word_tmul (l : List ι) (x : X.obj.V) (y : Y.obj.V) :
    factors X Y hX hY l (word (X.tensor Y) (hX.tensor hY) l (x ⊗ₜ[k] y)) =
      word X hX l x ⊗ₜ[k] word Y hY l y := by
  rw [factors_word, tensorWord, TensorProduct.congr_tmul]

end CatLib.QuantumGroup.Lusztig.WeightModule.Weyl
