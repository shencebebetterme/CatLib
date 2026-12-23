/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 00:35:09 +08:00
-/
module

public import CatLib.HopfAlgebra.Skew.Hopf
public import CatLib.HopfAlgebra.Functions.Basic
public import CatLib.HopfAlgebra.LarsonRadfordCriterion

/-! # The semisimple Hopf algebra of a finite group acting on another group -/

@[expose] public section
noncomputable section
namespace CatLib.SkewHopf.Functions
open SkewMonoidAlgebra Coalgebra HopfAlgebra FiniteDual
open scoped TensorProduct Classical FiniteFunctions
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable (k : Type*) [Field k] {F G : Type*} [Group F] [Group G] [MulDistribMulAction F G]
local notation "H" => SkewMonoidAlgebra (G → k) F

scoped instance (priority := high) pullback : MulSemiringAction F (G → k) where
  smul f a x := a (f⁻¹ • x)
  one_smul a := funext fun x => by change a ((1 : F)⁻¹ • x) = a x; simp
  mul_smul f g a := funext fun x => by
    change a ((f*g)⁻¹ • x) = a (g⁻¹ • (f⁻¹ • x))
    rw [mul_inv_rev,mul_smul]
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

scoped instance (priority := high) commute : SMulCommClass F k (G → k) := ⟨fun _ _ _ => rfl⟩

theorem pullback_apply (f : F) (a : G → k) (x : G) : (f • a) x = a (f⁻¹ • x) := rfl

variable [Finite G]

scoped instance compatible : Compatible k F (G → k) where
  counit_smul f a := by rw [FiniteFunctions.counit_apply,pullback_apply,smul_one]; rfl
  comul_smul f a := by
    apply FiniteFunctions.tensor_ext
    intro x y
    have e (t : (G → k) ⊗[k] (G → k)) :
        pair (FiniteFunctions.ev k x) (FiniteFunctions.ev k y)
          (TensorProduct.map (act k f) (act k f) t) =
          pair (FiniteFunctions.ev k (f⁻¹ • x)) (FiniteFunctions.ev k (f⁻¹ • y)) t := by
      induction t with
      | add a b ha hb => simp only [map_add,ha,hb]
      | tmul a b => rfl
    rw [e,FiniteFunctions.comul_apply,FiniteFunctions.comul_apply,pullback_apply,smul_mul']

theorem involutive : antipode k (A := H) ^ 2 = 1 := by
  apply LinearMap.ext
  intro a
  induction a with
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | single f a =>
    change inverse k (inverse k (single f a)) = single f a
    rw [inverse_single,inverse_single,inv_inv]
    congr 1
    funext x
    rw [pullback_apply,FiniteFunctions.antipode_apply,pullback_apply,
      FiniteFunctions.antipode_apply,smul_inv',inv_inv,inv_inv,smul_inv_smul]

variable [Finite F]

scoped instance finite : FiniteDimensional k (H) :=
  Module.Finite.equiv (coeffLinearEquiv (S := k) (k := G → k) (G := F)).symm

theorem semisimple [CharZero k] : IsSemisimpleRing (H) :=
  (IntegralPairing.semisimple_pair_of_involutive k (H) (involutive k)).1

end CatLib.SkewHopf.Functions
