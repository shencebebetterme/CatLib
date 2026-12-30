/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:55:15 +08:00
-/
module

public import CatLib.HopfAlgebra.HopfSubalgebra
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import CatLib.HopfAlgebra.Antipode

/-! # Triangular generators and coideals

Take a Hopf subalgebra K. We study the condition that a subspace V
contain every x for which Δx is g ⊗ x modulo H ⊗ V, for some unit g of K.
The smallest such space is stable under left multiplication by a generator
as soon as the lower terms act on that space.
-/

@[expose] public section
noncomputable section
namespace CatLib.HopfTriangular
open Coalgebra HopfAlgebra TensorProduct
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]
variable (K : Subalgebra k H)

def rightSpace (V : Submodule k H) : Submodule k (H ⊗[k] H) :=
  Submodule.span k {z | ∃ a b, b ∈ V ∧ z = a ⊗ₜ[k] b}

theorem right_mem {V : Submodule k H} (a : H) {b : H} (hb : b ∈ V) :
    a ⊗ₜ[k] b ∈ rightSpace V := Submodule.subset_span ⟨_,_,hb,rfl⟩

theorem right_mono {V W : Submodule k H} (le : V ≤ W) : rightSpace V ≤ rightSpace W := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,b,hb,rfl⟩
  exact right_mem a (le hb)

theorem right_mul {U V W : Submodule k H}
    (st : ∀ a ∈ U, ∀ b ∈ V, a * b ∈ W)
    {x y : H ⊗[k] H} (hx : x ∈ rightSpace U) (hy : y ∈ rightSpace V) :
    x * y ∈ rightSpace W := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx
  | mem t ht =>
    obtain ⟨a,b,hb,rfl⟩ := ht
    induction hy using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx
    | mem t ht =>
      obtain ⟨c,d,hd,rfl⟩ := ht
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      exact right_mem _ (st _ hb _ hd)

def Saturated (V : Submodule k H) : Prop :=
  ∀ (x : H) (g : Kˣ), comul x - ((g : K) : H) ⊗ₜ[k] x ∈ rightSpace V → x ∈ V

def hull : Submodule k H := sInf {V | Saturated K V}

theorem hull_saturated : Saturated K (hull K) := by
  intro x g hx
  refine Submodule.mem_sInf.mpr fun V hV => ?_
  exact (show Saturated K V from hV) x g (right_mono (sInf_le hV) hx)

theorem one_mem_hull : 1 ∈ hull K := by
  apply hull_saturated K 1 1
  simp [Algebra.TensorProduct.one_def]

def stabilizer (V : Submodule k H) : Subalgebra k H where
  carrier := {a | ∀ x ∈ V, a*x ∈ V}
  add_mem' := fun {x y} hx hy a ha => by
    rw [add_mul]
    exact V.add_mem (hx a ha) (hy a ha)
  mul_mem' := fun {x y} hx hy a ha => by
    rw [mul_assoc]
    exact hx _ (hy a ha)
  algebraMap_mem' := fun r a ha => by
    rw [← Algebra.smul_def]
    exact V.smul_mem _ ha
  zero_mem' := fun x _ => by simp
  one_mem' := fun x hx => by simpa

/-- A triangular coproduct normalizes the smallest saturated subspace
when every lower term does. -/
theorem stabilizer_saturated : Saturated K (stabilizer (hull K)).toSubmodule := by
  intro x g hx
  let M := hull K
  let U := (stabilizer M).toSubmodule
  let N := M ⊓ M.comap (LinearMap.mulLeft k x)
  suffices sat : Saturated K N from
    fun y hy => (show y ∈ N from (sInf_le (s := {V | Saturated K V}) sat : hull K ≤ N) hy).2
  intro y h hy
  have ym : y ∈ M := hull_saturated K y h (right_mono inf_le_left hy)
  have yc : comul y ∈ rightSpace M :=
    sub_add_cancel (comul y) (((h : K) : H) ⊗ₜ[k] y) ▸
      add_mem (right_mono (show N ≤ M from inf_le_left) hy) (right_mem _ ym)
  refine ⟨ym, hull_saturated K (x*y) (g*h) ?_⟩
  have h₁ := right_mul (U := U) (W := M) (fun a ha b hb => ha b hb) hx yc
  have h₂ : (((g : K) : H) ⊗ₜ[k] x) * (comul y - ((h : K) : H) ⊗ₜ[k] y) ∈ rightSpace M := by
    generalize (comul y - ((h : K) : H) ⊗ₜ[k] y) = z at hy ⊢
    induction hy using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
    | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha
    | mem t ht =>
      obtain ⟨a,b,hb,rfl⟩ := ht
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      exact right_mem _ (show x*b ∈ M from hb.2)
  rw [Bialgebra.comul_mul]
  have t := add_mem h₁ h₂
  rw [sub_mul, mul_sub, sub_add_sub_cancel, Algebra.TensorProduct.tmul_mul_tmul] at t
  exact t

end CatLib.HopfTriangular
