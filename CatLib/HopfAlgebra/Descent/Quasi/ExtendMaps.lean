/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:44:55 +08:00
-/
module

public import CatLib.HopfAlgebra.Descent.Quasi.ReflectLaws

/-! # Extending multiplicativity and antimultiplicativity from the coefficient model -/

@[expose] public section
noncomputable section
namespace CatLib.ScalarDescent.Quasi
open Module Function
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {R k ι κ : Type*} [CommRing R] [Field k] [Algebra R k]
    {A H B D : Type*} [Ring A] [Algebra R A] [Ring B] [Algebra R B]
    [Ring H] [Algebra k H] [Algebra R H] [IsScalarTower R k H]
    [Ring D] [Algebra k D] [Algebra R D] [IsScalarTower R k D]

omit [IsScalarTower R k H] [IsScalarTower R k D] in
theorem Comparison.extend_mul {m : Comparison R k ι A H} {p : Comparison R k κ B D}
    {f : A →ₗ[R] B} {F : H →ₗ[k] D} (a : m.Matches p f F)
    (e : ∀ x y, f (x*y) = f x * f y) :
    ∀ x y, F (x*y) = F x * F y := by
  refine m.spanning ?_ ?_ ?_ ?_
  · intro y; simp
  · intro x y hx hy z
    rw [add_mul,map_add,hx,hy,map_add,add_mul]
  · intro c x hx y
    rw [smul_mul_assoc,map_smul,hx,map_smul,smul_mul_assoc]
  intro x
  refine m.spanning ?_ ?_ ?_ ?_
  · simp
  · intro y z hy hz
    rw [mul_add,map_add,hy,hz,map_add,mul_add]
  · intro c y hy
    rw [mul_smul_comm,map_smul,hy,map_smul,mul_smul_comm]
  intro y
  rw [← m.mul,← a,e,p.mul,a,a]

omit [IsScalarTower R k H] in
theorem Comparison.extend_anti {m : Comparison R k ι A H} {f : A →ₗ[R] A} {F : H →ₗ[k] H}
    (a : m.Matches m f F) (e : ∀ x y, f (x*y) = f y * f x) :
    ∀ x y, F (x*y) = F y * F x := by
  refine m.spanning ?_ ?_ ?_ ?_
  · intro y; simp
  · intro x y hx hy z
    rw [add_mul,map_add,hx,hy,map_add,mul_add]
  · intro c x hx y
    rw [smul_mul_assoc,map_smul,hx,map_smul,mul_smul_comm]
  intro x
  refine m.spanning ?_ ?_ ?_ ?_
  · simp
  · intro y z hy hz
    rw [mul_add,map_add,hy,hz,map_add,add_mul]
  · intro c y hy
    rw [mul_smul_comm,map_smul,hy,map_smul,smul_mul_assoc]
  intro y
  rw [← m.mul,← a,e,m.mul,a,a]

end CatLib.ScalarDescent.Quasi
