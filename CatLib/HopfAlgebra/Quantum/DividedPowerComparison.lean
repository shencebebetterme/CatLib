/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:08:42 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.DividedPowerHopf
public import CatLib.HopfAlgebra.Quantum.DividedPowerRelations
import CatLib.HopfAlgebra.Transport

/-! # Comparing the Drinfeld–Jimbo and Lusztig specializations

The map from the ordinary presentation preserves the coproduct, counit
and antipode. Its image need not generate the entire specialization
when quantum factorials vanish.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open TensorProduct HopfAlgebra
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type*} [Field k] (D : Datum k ι)

private def deltaSymbol : Generator ι → integral D ⊗[Coeff] integral D
  | .E i => symbol D (.E i) ⊗ₜ[Coeff] symbol D (.K i) + 1 ⊗ₜ[Coeff] symbol D (.E i)
  | .F i => symbol D (.F i) ⊗ₜ[Coeff] 1 + symbol D (.Kinv i) ⊗ₜ[Coeff] symbol D (.F i)
  | .K i => symbol D (.K i) ⊗ₜ[Coeff] symbol D (.K i)
  | .Kinv i => symbol D (.Kinv i) ⊗ₜ[Coeff] symbol D (.Kinv i)

theorem augmentation_generator (a : Generator ι) :
    specializedAugmentation D (generator D a) = epsilon k a := by
  cases a with
  | E i => exact (counit_dp D .pos i 1).trans (ite_eq_right (by decide))
  | F i => exact (counit_dp D .neg i 1).trans (ite_eq_right (by decide))
  | K i => exact counit_torus D i
  | Kinv i => exact counit_torusInv D i

variable [CharZero k]

theorem coproduct_generator (a : Generator ι) :
    specializedCoproduct D (generator D a) =
      Algebra.TensorProduct.map (fromOrdinary D) (fromOrdinary D) (delta D a) := by
  have e : tensorMap D (deltaSymbol D a) = coproduct (generic D) (symbol D a).val := by
    rw [symbol_val, coproduct_gen]
    cases a <;> simp only [deltaSymbol, delta, map_add, tensorMap_tmul, Subalgebra.coe_one,
      symbol_val, E, F, K, Kinv]
  rw [generator, specializedCoproduct_apply, deltaOnIntegral_eq D _ _ e]
  cases a <;> simp only [deltaSymbol, delta, map_add, specializeTensor_tmul, map_one,
    Algebra.TensorProduct.map_tmul, E, F, K, Kinv, fromOrdinary_gen, generator]

/-- The ordinary-to-divided comparison as a bialgebra homomorphism. -/
def fromOrdinaryBialgHom : U D →ₐc[k] Specialized D := by
  refine BialgHom.ofAlgHom (fromOrdinary D) ?_ ?_
  · apply QuantumGroup.hom_ext D
    intro a
    change specializedAugmentation D (fromOrdinary D (gen D a)) = augmentation D (gen D a)
    rw [fromOrdinary_gen, augmentation_generator, augmentation_gen]
  · apply QuantumGroup.hom_ext D
    intro a
    change Algebra.TensorProduct.map (fromOrdinary D) (fromOrdinary D) (coproduct D (gen D a)) =
      specializedCoproduct D (fromOrdinary D (gen D a))
    rw [coproduct_gen, fromOrdinary_gen, coproduct_generator]

@[simp] theorem fromOrdinaryBialgHom_apply (x : U D) :
    fromOrdinaryBialgHom D x = fromOrdinary D x := rfl

theorem antipode_fromOrdinary (x : U D) :
    antipode k (fromOrdinary D x) = fromOrdinary D (antipode k x) :=
  antipode_bialgHom (fromOrdinaryBialgHom D) x

end CatLib.QuantumGroup.Lusztig
