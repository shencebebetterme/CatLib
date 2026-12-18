/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 19:28:33 +08:00
-/
module

public import CatLib.HopfAlgebra.HigherIndicators.Canonical

/-! # Inducing a representation to the Drinfeld double -/

@[expose] public section
noncomputable section
namespace CatLib.HigherIndicator
open HopfAlgebra Coalgebra WithConv QuantumDouble IntegralPairing Module
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
universe u
variable (k : Type u) {H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "D" => WithConv (Module.Dual k H)
local notation "N" => finrank k H
local notation "ε" => Bialgebra.counitAlgHom k H
local notation "S" => antipode k (A := H)
local notation "I₀" => integral k H
set_option maxHeartbeats 700000

variable {V : Type*} [AddCommGroup V] [Module k V] (π : H →ₐ[k] End k V)
local notation "T" => Units.val (canonical k H)
local notation "L" => Algebra.lmul k (D)
local notation "P" => HopfIndicator.power k H
attribute [local instance] dualFinite

open HopfExponent HopfExponent.Det
local notation "B" => reconstructed k H
local notation "U" => Units.val (QuasitriangularStructure.drinfeldUnit (quasitriangular k H))
local notation "J" => ofAlgebra k H
local notation "s" => (antipode k (A := reconstructed k H)) ∘ₗ AlgHom.toLinearMap (ofDual k H)
local notation "E" => code k H
local notation "W" => V ⊗[k] D
local notation "R" => pair π (L)

/-- The induced module has vector space V ⊗ H*. The antipode in
the dual coordinates makes the Drinfeld element act by the canonical tensor. -/
def orbit : (B) →ₗ[k] V →ₗ[k] (W) :=
  LinearMap.lcomp k (W) ((TensorProduct.mk k V (D)).flip 1)
    ∘ₗ (R).toLinearMap ∘ₗ (E).symm.toLinearMap

local notation "o" => orbit k π

theorem orbit_code (x : H) (p : D) (v : V) :
    (o) ((E) (x ⊗ₜ[k] p)) v = π x v ⊗ₜ[k] p := by
  change (R) ((E).symm ((E) _)) (v ⊗ₜ[k] 1) = _
  rw [LinearEquiv.symm_apply_apply,pair_tmul,TensorProduct.map_tmul]
  change π x v ⊗ₜ[k] (p*1) = _
  rw [mul_one]

theorem orbit_one (v : V) : (o) 1 v = v ⊗ₜ[k] 1 := by
  have e := orbit_code k π 1 1 v
  rwa [← Algebra.TensorProduct.one_def,code_one,map_one π,Module.End.one_apply] at e

theorem orbit_dual (p : D) (v : V) : (o) ((s) p) v = v ⊗ₜ[k] p := by
  have e := orbit_code k π 1 p v
  rw [code_tmul,map_one (J),mul_one,map_one π,Module.End.one_apply] at e
  exact e

theorem orbit_balanced (a : B) (x : H) (v : V) :
    (o) (a * (J) x) v = (o) a (π x v) := by
  obtain ⟨z,rfl⟩ := (E).surjective a
  induction z with
  | add z w hz hw =>
    rw [map_add,add_mul,map_add,LinearMap.add_apply,hz,hw,map_add,LinearMap.add_apply]
  | tmul y p =>
    have e : (E) (y ⊗ₜ[k] p) * (J) x = (E) ((y*x) ⊗ₜ[k] p) := by
      rw [code_tmul,code_tmul,map_mul,mul_assoc]
    rw [e,orbit_code,orbit_code,map_mul]
    rfl

def operator : (B) →ₗ[k] End k (W) where
  toFun a := TensorProduct.lift ((o) ∘ₗ (LinearMap.mulLeft k a) ∘ₗ (s)).flip
  map_add' a c := TensorProduct.ext' fun v p => by
    change (o) ((a+c) * (s) p) v = (o) (a * (s) p) v + (o) (c * (s) p) v
    rw [add_mul,map_add,LinearMap.add_apply]
  map_smul' t a := TensorProduct.ext' fun v p => by
    change (o) ((t • a) * (s) p) v = t • (o) (a * (s) p) v
    rw [smul_mul_assoc,map_smul,LinearMap.smul_apply]

theorem operator_tmul (a : B) (v : V) (p : D) :
    operator k π a (v ⊗ₜ[k] p) = (o) (a * (s) p) v := rfl

theorem operator_orbit (a c : B) (v : V) :
    operator k π a ((o) c v) = (o) (a*c) v := by
  obtain ⟨z,rfl⟩ := (E).surjective c
  induction z with
  | add z w hz hw =>
    simp only [map_add,LinearMap.add_apply,mul_add,hz,hw]
  | tmul x p =>
    rw [orbit_code,operator_tmul,code_tmul,← mul_assoc,orbit_balanced]
    rfl

def induced : (B) →ₐ[k] End k (W) := by
  refine AlgHom.ofLinearMap (operator k π) ?_ ?_
  · apply TensorProduct.ext'
    intro v p
    rw [operator_tmul,one_mul,orbit_dual]
    rfl
  · intro a c
    apply TensorProduct.ext'
    intro v p
    rw [Module.End.mul_apply,operator_tmul,operator_tmul,operator_orbit,mul_assoc]

theorem induced_orbit (a c : B) (v : V) :
    induced k π a ((o) c v) = (o) (a*c) v := operator_orbit k π a c v

end CatLib.HigherIndicator
