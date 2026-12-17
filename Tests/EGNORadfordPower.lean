/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:36:47 +08:00
-/
import CatLib.TensorCategory.Distinguished.RadfordPower
import CatLib.TensorCategory.Distinguished.Invertible

/-! EGNO 7.19.2, including the nonsemisimple finite tensor case. -/

open CategoryTheory CategoryTheory.MonoidalCategory CatLib CatLib.Radford

section FiniteTensor

variable (k : Type*) [Field k] {C : Type*} [Category* C] [FiniteTensorCategory k C]
  {D : C}

example (hD : IsTensorInvertible D)
    (s : Crossing (leftTensorator C) (rightTensorator C) D) :
    ∃ n : ℕ, 0 < n ∧ ∃ i : power (doubleLeftDual C) n ≅ power (doubleDual C) n, ∀ X Y,
      (powerTensor (leftTensorator C) n X Y).hom ≫ i.hom.app (X ⊗ Y) =
        (i.hom.app X ⊗ₘ i.hom.app Y) ≫ (powerTensor (rightTensorator C) n X Y).hom := by
  let := RingCategory.simpleUnit (C := C) k
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  exact exists_doubleDual_power_iso hD s.iso s.natural s.tensor

example (e : D ≅ 𝟙_ C) (s : Crossing (leftTensorator C) (rightTensorator C) D) :
    ∃ i : doubleLeftDual C ≅ doubleDual C, ∀ X Y,
      (doubleLeftDualTensor X Y).hom ≫ i.hom.app (X ⊗ Y) =
        (i.hom.app X ⊗ₘ i.hom.app Y) ≫ (doubleDualTensor X Y).hom :=
  ⟨(s.transport e).toIso, (s.transport e).toIso_tensor⟩

end FiniteTensor

section Generators

variable {C : Type*} [Category* C] [MonoidalCategory C] {F G : C ⥤ C}
  {a : Tensorator F} {b : Tensorator G} {D : C}

example (s : Crossing a b D) (h : Coherent b) (unit : G.obj (𝟙_ C) ≅ 𝟙_ C)
    (fixed : G.obj D ≅ D) {n : ℕ} (e : tensorPowerObject D n ≅ 𝟙_ C) :
    ∃ i : power F n ≅ power G n, ∀ X Y, (powerTensor a n X Y).hom ≫ i.hom.app (X ⊗ Y) =
      (i.hom.app X ⊗ₘ i.hom.app Y) ≫ (powerTensor b n X Y).hom :=
  s.power_iso h unit fixed e

end Generators

#print axioms CatLib.Radford.rightDualTensor_associativity
#print axioms CatLib.Radford.doubleDualTensor_associativity
#print axioms CatLib.finite_tensorUnits
#print axioms CatLib.IsTensorInvertible.exists_tensorPower_iso_unit
#print axioms CatLib.Radford.Crossing.toIso_tensor
#print axioms CatLib.Radford.Crossing.iterate
#print axioms CatLib.Radford.Crossing.power_iso
#print axioms CatLib.Radford.Crossing.exists_power_iso
#print axioms CatLib.Radford.exists_doubleDual_power_iso
