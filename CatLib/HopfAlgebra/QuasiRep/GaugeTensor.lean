module

public import CatLib.HopfAlgebra.QuasiGauge
public import CatLib.HopfAlgebra.QuasiRep.Monoidal
public import CatLib.HopfAlgebra.FiniteModuleRep.Restriction

/-! # The tensor comparison for restriction along a gauge equivalence

If the transported coproduct is J⁻¹ΔJ, applying J to two modules converts
the tensor product of restrictions into the restriction of the tensor product.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuasiBialgebra.GaugeEquiv

open CategoryTheory MonoidalCategory FiniteModuleRep
open scoped TensorProduct
universe u v w
variable {k : Type u} {A : Type v} {B : Type w} [Field k]
  [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {Q : QuasiBialgebra k A} {R : QuasiBialgebra k B} (E : Q.GaugeEquiv R)

set_option backward.isDefEq.respectTransparency false

local notation "F" => restrict k E.e.toAlgHom
local notation "J" => E.twist.J.val

/-- The identity of the ground field intertwines the two counit actions. -/
def restrictUnitIso : Q.unit ≅ (F).obj R.unit :=
  isoMk (Iso.refl (𝟙_ (ModuleCat.{u} k))) (fun a r => by
    change Q.counit a * (show k from r) = R.counit (E.e a) * (show k from r)
    rw [E.counit])

variable (X Y : FiniteModuleRep k B)

/-- The tensor product of restricted representations acts by the twisted coproduct. -/
theorem restrict_tensor_action (a : A) :
    (Q.tensor ((F).obj X) ((F).obj Y)).ρ a =
      X.tensorAction Y (E.twist.twistedDelta (E.e a)) := by
  rw [← E.delta]
  refine TensorProduct.ext' fun (x : X.V) (y : Y.V) => ?_
  refine (Q.tensor_ρ_apply_tmul ((F).obj X) ((F).obj Y) a x y).trans ?_
  refine Eq.trans ?_ (X.tensorAction_apply_tmul Y
    (Algebra.TensorProduct.map E.e.toAlgHom E.e.toAlgHom (Q.delta a)) x y).symm
  change _ = TensorProduct.map (X.eval x) (Y.eval y)
    (TensorProduct.map E.e.toAlgHom.toLinearMap E.e.toAlgHom.toLinearMap (Q.delta a))
  rw [TensorProduct.map_map]
  rfl

/-- Applying the twist intertwines the transported and original coproducts. -/
theorem tensorator_comm (a : A) (t : X.V ⊗[k] Y.V) :
    X.tensorAction Y J ((Q.tensor ((F).obj X) ((F).obj Y)).ρ a t) =
      (R.tensor X Y).ρ (E.e a) (X.tensorAction Y J t) := by
  rw [E.restrict_tensor_action, tensor_ρ]
  have h : J * E.twist.twistedDelta (E.e a) = R.delta (E.e a) * J := by
    simp [Twist.twistedDelta, ← mul_assoc]
  exact congrArg (fun f : Module.End k (X.V ⊗[k] Y.V) => f t)
    (show X.tensorAction Y J * X.tensorAction Y (E.twist.twistedDelta (E.e a)) =
      X.tensorAction Y (R.delta (E.e a)) * X.tensorAction Y J by
        rw [← map_mul, ← map_mul, h])

/-- The invertible action of the gauge tensor. -/
def tensoratorEquiv : (X.V ⊗[k] Y.V) ≃ₗ[k] (X.V ⊗[k] Y.V) :=
  LinearEquiv.ofLinearMap (X.tensorAction Y J) (X.tensorAction Y E.twist.J.inv)
    (show X.tensorAction Y J * X.tensorAction Y E.twist.J.inv = 1 by
      rw [← map_mul, Units.val_inv, map_one])
    (show X.tensorAction Y E.twist.J.inv * X.tensorAction Y J = 1 by
      rw [← map_mul, Units.inv_val, map_one])

/-- The tensor comparison, with the convention for J of EGNO Definition 5.12.6. -/
def restrictTensorIso :
    Q.tensor ((F).obj X) ((F).obj Y) ≅ (F).obj (R.tensor X Y) :=
  isoMk (E.tensoratorEquiv X Y).toModuleIso (E.tensorator_comm X Y)

theorem restrictTensorIso_hom_apply (t : X.V ⊗[k] Y.V) :
    (E.restrictTensorIso X Y).hom.hom.hom t = X.tensorAction Y J t := rfl

variable {X Y} {X' Y' : FiniteModuleRep k B}

/-- Intertwiners commute with the action of the twist in both variables. -/
theorem restrictTensorIso_naturality (f : X ⟶ X') (g : Y ⟶ Y') :
    Q.tensorMap ((F).map f) ((F).map g) ≫ (E.restrictTensorIso X' Y').hom =
      (E.restrictTensorIso X Y).hom ≫ (F).map (R.tensorMap f g) := by
  refine hom_ext (ModuleCat.hom_ext (TensorProduct.ext' fun (x : X.V) (y : Y.V) => ?_))
  change X'.tensorAction Y' J (f.hom.hom x ⊗ₜ[k] g.hom.hom y) =
    TensorProduct.map f.hom.hom g.hom.hom (X.tensorAction Y J (x ⊗ₜ[k] y))
  rw [tensorAction_apply_tmul, tensorAction_apply_tmul, TensorProduct.map_map, eval_map, eval_map]

variable (X)

/-- Normalization makes J act trivially with the unit on the left. -/
theorem tensorator_unit_left : R.unit.tensorAction X J = 1 := by
  refine TensorProduct.ext' fun (r : k) (x : X.V) => ?_
  have h : R.counit.toLinearMap.rTensor B J = (1 : k) ⊗ₜ[k] (1 : B) :=
    (TensorProduct.lid k B).injective <| E.twist.counit_left.trans (one_smul k (1 : B)).symm
  rw [tensorAction_apply_tmul, eval_unit, ← LinearMap.map_rTensor, h, TensorProduct.map_tmul]
  simp
  exact congrArg (fun c : k => c ⊗ₜ[k] x) (one_mul r)

/-- Normalization makes J act trivially with the unit on the right. -/
theorem tensorator_unit_right : X.tensorAction R.unit J = 1 := by
  refine TensorProduct.ext' fun (x : X.V) (r : k) => ?_
  have h : R.counit.toLinearMap.lTensor B J = (1 : B) ⊗ₜ[k] (1 : k) :=
    (TensorProduct.rid k B).injective <| E.twist.counit_right.trans (one_smul k (1 : B)).symm
  rw [tensorAction_apply_tmul, eval_unit, ← LinearMap.map_lTensor, h, TensorProduct.map_tmul]
  simp
  exact congrArg (fun c : k => x ⊗ₜ[k] c) (one_mul r)

end CatLib.QuasiBialgebra.GaugeEquiv
