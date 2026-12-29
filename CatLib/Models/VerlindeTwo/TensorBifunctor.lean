/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:28:54 +08:00
-/
module

public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import CatLib.Models.VerlindeTwo.TensorObject
public import CatLib.HopfAlgebra.Quantum.SL2.TiltingQuotient

/-! # The actual tensor bifunctor on the trace quotient

The object part is the full product module, with its product basis.
On either side the tensor ideal property makes the map independent of
the representative. On simultaneous representatives it is the Kronecker
product, with no choice of simple decomposition.
-/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo.Summand
open CategoryTheory Matrix
open MonoidalCategory hiding tensorObj
open QuantumSL2.Generators.Summand (tensorObj tensorMap tensorMap_comp tensorMap_add_left
  tensorMap_add_right tensorMap_smul_left tensorMap_smul_right)
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {k : Type} [Field k] {q : k} {hq : IsPrimitiveRoot q 8}
    {X X' X'' Y Y' Y'' : Summand hq}

local notation "P" => project hq

variable [CharZero k]

/-- The quantum trace relation is a tensor congruence for the ordinary
tensor product, independently of the transported recoupling structure. -/
theorem tensorStable (hq : IsPrimitiveRoot q 8) : TensorStable (qtrace hq).relation := by
  have h : q ≠ q⁻¹ := by
    intro e
    apply hq.pow_ne_one_of_pos_of_lt (show 2 ≠ 0 by decide) (by decide)
    rw [sq, ← mul_inv_cancel₀ (hq.ne_zero (by decide))]
    exact congrArg (q * ·) e
  exact QuantumSL2.Generators.Summand.tensorStable (alcove_isRepresentation hq) h
    (alcove_isSchur hq) fun X => Envelope.resolve X.presentation

/-- Use the descended tensor product as a bifunctor. The monoidal structure
in fusion coordinates is compared with it by the normalized channels. -/
def quotientTensor (hq : IsPrimitiveRoot q 8) :
    Quotient hq ⥤ Quotient hq ⥤ Quotient hq :=
  let := tensorStable hq
  curriedTensor (Quotient hq)

theorem quotientTensor_obj (X Y : Summand hq) :
    ((quotientTensor hq).obj ((P).obj X)).obj ((P).obj Y) = (P).obj (tensorObj X Y) := rfl

theorem quotientTensor_obj_map (X : Summand hq) (g : Y ⟶ Y') :
    ((quotientTensor hq).obj ((P).obj X)).map ((P).map g) =
      (P).map (tensorMap (𝟙 X) g) := rfl

theorem quotientTensor_map_app (f : X ⟶ X') (Y : Summand hq) :
    ((quotientTensor hq).map ((P).map f)).app ((P).obj Y) =
      (P).map (tensorMap f (𝟙 Y)) := rfl

theorem quotientTensor_map (f : X ⟶ X') (g : Y ⟶ Y') :
    ((quotientTensor hq).map ((P).map f)).app ((P).obj Y) ≫
      ((quotientTensor hq).obj ((P).obj X')).map ((P).map g) = (P).map (tensorMap f g) := by
  rw [quotientTensor_map_app,quotientTensor_obj_map,← (P).map_comp,
    ← tensorMap_comp,Category.comp_id,Category.id_comp]

variable (hq)

instance quotientTensorAdditive : (quotientTensor hq).Additive where
  map_add := by
    rintro ⟨X⟩ ⟨X'⟩ ⟨f⟩ ⟨g⟩
    ext Y
    change (P).map (tensorMap (f+g) (𝟙 Y.as)) =
      (P).map (tensorMap f (𝟙 Y.as)) + (P).map (tensorMap g (𝟙 Y.as))
    rw [tensorMap_add_left,(P).map_add]

instance quotientTensorLinear : (quotientTensor hq).Linear k where
  map_smul := by
    rintro ⟨X⟩ ⟨X'⟩ ⟨f⟩ r
    ext Y
    change (P).map (tensorMap (r • f) (𝟙 Y.as)) = r • (P).map (tensorMap f (𝟙 Y.as))
    rw [tensorMap_smul_left,(P).map_smul]

instance quotientTensorObjAdditive (X : Quotient hq) : ((quotientTensor hq).obj X).Additive where
  map_add := by
    rintro ⟨Y⟩ ⟨Y'⟩ ⟨f⟩ ⟨g⟩
    change (P).map (tensorMap (𝟙 X.as) (f+g)) =
      (P).map (tensorMap (𝟙 X.as) f) + (P).map (tensorMap (𝟙 X.as) g)
    rw [tensorMap_add_right,(P).map_add]

instance quotientTensorObjLinear (X : Quotient hq) : ((quotientTensor hq).obj X).Linear k where
  map_smul := by
    rintro ⟨Y⟩ ⟨Y'⟩ ⟨f⟩ r
    change (P).map (tensorMap (𝟙 X.as) (r • f)) = r • (P).map (tensorMap (𝟙 X.as) f)
    rw [tensorMap_smul_right,(P).map_smul]

instance quotientTensorFlipAdditive (Y : Quotient hq) :
    ((quotientTensor hq).flip.obj Y).Additive where
  map_add {_ _} {f g} := congrArg (fun t => t.app Y)
    ((quotientTensor hq).map_add (f := f) (g := g))

instance quotientTensorFlipLinear (Y : Quotient hq) :
    ((quotientTensor hq).flip.obj Y).Linear k where
  map_smul f r := congrArg (fun t => t.app Y) ((quotientTensor hq).map_smul r f)

end CatLib.VerlindeTwo.Summand
