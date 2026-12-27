/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:41:28 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumDouble.DrinfeldFactors
public import CatLib.HopfAlgebra.QuantumDouble.Product

/-! # The winding action in Radford's formula

For a character χ the transpose on the dual sends f to χ⁻¹ f χ,
using convolution. In the double it is conjugation by the dual generator.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumDouble
open Coalgebra HopfAlgebra WithConv
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "D" => WithConv (Module.Dual k H)
local notation "S⁻" => HasBijectiveAntipode.inverse (finite_antipode_bijective k H)
attribute [local instance] dualCopHopfAlgebra

theorem inverseCharacter_apply (χ : GroupLike k D) (x : H) :
    (χ⁻¹).val.ofConv x = χ.val.ofConv ((S⁻) x) :=
  dualCopAntipode_apply k H χ.val x

theorem translate_character (χ : GroupLike k D) (a c : H) :
    translateDual k H χ.val a c = (χ.val.ofConv c * (χ⁻¹).val.ofConv a) • χ.val := by
  rw [inverseCharacter_apply]
  apply WithConv.ext
  apply LinearMap.ext
  intro x
  change (characterAlgHom k H χ) (c*x*((S⁻) a)) =
    ((characterAlgHom k H χ) c * (characterAlgHom k H χ) ((S⁻) a)) * (characterAlgHom k H χ) x
  rw [map_mul, map_mul]
  ring

/-- Winding by χ first evaluates χ⁻¹ on the first leg of Δ²(x)
and χ on the last. The representation-independent description is
`winding_pair` below. -/
def winding (χ : GroupLike k D) (x : H) : H :=
  ∑ i ∈ (ℛ k x).index, ∑ j ∈ (ℛ k ((ℛ k x).left i)).index,
    (χ.val.ofConv ((ℛ k x).right i) * (χ⁻¹).val.ofConv ((ℛ k ((ℛ k x).left i)).left j)) •
      (ℛ k ((ℛ k x).left i)).right j

theorem winding_pair (χ : GroupLike k D) (x : H) (f : D) :
    f.ofConv (winding k H χ x) = (((χ⁻¹).val * f) * χ.val).ofConv x := by
  rw [(ℛ k x).convMul_apply]
  simp only [winding, map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(ℛ k ((ℛ k x).left i)).convMul_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem character_mul_generator (χ : GroupLike k D) (x : H) :
    ofDual k H χ.val * ofAlgebra k H x = ofAlgebra k H (winding k H χ x) * ofDual k H χ.val := by
  rw [cross_relation, cross, winding]
  simp only [map_sum, translate_character, TensorProduct.tmul_smul, map_smul, ordered_eq_mul,
    Finset.sum_mul, smul_mul_assoc]

end CatLib.QuantumDouble
