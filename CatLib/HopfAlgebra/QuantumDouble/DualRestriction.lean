/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 21:18:14 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumDouble.IntegralDual

/-! # Dualizing finite Hopf algebra morphisms -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumDouble
open Module Coalgebra HopfAlgebra WithConv
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 8192
attribute [local instance] dualHopfAlgebra
variable {k A B : Type*} [Field k] [Ring A] [Ring B] [HopfAlgebra k A] [HopfAlgebra k B]
    [FiniteDimensional k A] [FiniteDimensional k B]
    (f : A →ₐc[k] B)

local notation "V" => WithConv (Dual k A)
local notation "W" => WithConv (Dual k B)

/-- Restriction of functionals. -/
def pull : (W) →ₗ[k] (V) :=
  (WithConv.linearEquiv k _).symm.toLinearMap ∘ₗ
    f.toLinearMap.dualMap ∘ₗ (WithConv.linearEquiv k _).toLinearMap

omit [FiniteDimensional k A] [FiniteDimensional k B] in
theorem pull_apply (p : W) (x : A) : (pull f p).ofConv x = p.ofConv (f x) := rfl

omit [FiniteDimensional k A] [FiniteDimensional k B] in
theorem pull_mul (p q : W) : pull f (p * q) = pull f p * pull f q := by
  apply WithConv.ext
  apply LinearMap.ext
  intro a
  rw [pull_apply,← pair_comul,← pair_comul,← CoalgHomClass.map_comp_comul_apply f]
  generalize comul (R:=k) a = t
  induction t with
  | add _ _ h j => simp only [map_add,h,j]
  | tmul x y => rw [TensorProduct.map_tmul]; rfl

theorem pull_comul (p : W) :
    TensorProduct.map (pull f) (pull f) (comul (R:=k) p) = comul (R:=k) (pull f p) := by
  apply (dualPair k A).injective
  refine TensorProduct.ext' fun a b => ?_
  rw [dual_comul,dual_comul,dualComul_apply,pull_apply,map_mul,← dualComul_apply k B]
  generalize dualComul k B p = t
  induction t with
  | add _ _ h j => simp only [map_add,LinearMap.add_apply,h,j]
  | tmul x y => rw [TensorProduct.map_tmul,dualPair_tmul,dualPair_tmul]; rfl

/-- The ordinary dual is contravariant for finite Hopf algebras. -/
def transpose : (W) →ₐc[k] (V) where
  toCoalgHom := {
    toLinearMap := pull f
    counit_comp := LinearMap.ext fun p => by
      change p.ofConv (f 1) = p.ofConv 1
      rw [map_one]
    map_comp_comul := LinearMap.ext (pull_comul f) }
  map_mul' := pull_mul f
  map_one' := by
    apply WithConv.ext
    apply LinearMap.ext
    exact CoalgHomClass.counit_comp_apply f

theorem transpose_onto (h : Function.Injective f) : Function.Surjective (transpose f) := by
  intro p
  obtain ⟨q,e⟩ := LinearMap.dualMap_surjective_of_injective (f:=f.toLinearMap) h p.ofConv
  exact ⟨toConv q,WithConv.ext e⟩

end CatLib.QuantumDouble
