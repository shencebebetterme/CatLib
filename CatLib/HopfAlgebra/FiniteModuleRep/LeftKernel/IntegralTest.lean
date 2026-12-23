/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 16:10:29 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.LeftKernel.Coinvariants
public import CatLib.HopfAlgebra.HigherIndicators.Regular

/-! # An integral test for the inclusion of a left coideal in a left kernel -/

@[expose] public section
noncomputable section
namespace CatLib.LeftCoideal
open HopfAlgebra Coalgebra WithConv IntegralPairing Module
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]

def Stable (V : Submodule k H) : Prop :=
  ∀ (x : H), x ∈ V → ∀ f : Dual k H, leg f x ∈ V

theorem Stable.exists_normalized {V : Submodule k H} (h : Stable V) (nz : V ≠ ⊥) :
    ∃ x ∈ V, counit (R := k) x = 1 := by
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one k nx
  exact ⟨_,h x hx f,(leg_counit f x).trans hf⟩

theorem eval_leg (f g : Dual k H) (a : H) :
    g (leg f a) = (toConv f * toConv g).ofConv a := by
  let r := ℛ k a
  rw [r.convMul_apply,leg,LinearMap.comp_apply,← r.eq,map_sum,map_sum]
  simp only [slice_tmul,map_smul,smul_eq_mul]

variable [FiniteDimensional k H] [CharZero k]

theorem regular_leg (inv : (antipode k (A := H)) ^ 2 = 1) (f : Dual k H) (a : H) :
    (regularCharacter k H).ofConv (leg f a) =
      f 1 * (regularCharacter k H).ofConv a := by
  obtain ⟨L,hL,nL⟩ := exists_dual_leftIntegral k H
  have : Nontrivial H := ⟨0,1,fun e => zero_ne_one (α := k)
    (by simpa using congrArg (Bialgebra.counitAlgHom k H) e)⟩
  have nz : (finrank k H : k) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  have n : L.ofConv 1 ≠ 0 := by
    intro e
    have z := HigherIndicator.regular_trace k H inv hL nL
    apply nL
    apply WithConv.ext
    ext x
    exact (mul_eq_zero.mp (by simpa [e] using (z x).symm :
      (finrank k H : k) * L.ofConv x = 0)).resolve_left nz
  apply mul_left_cancel₀ n
  rw [mul_left_comm _ (f 1),HigherIndicator.regular_trace k H inv hL nL,
    HigherIndicator.regular_trace k H inv hL nL,eval_leg]
  change _ * (toConv f * L).ofConv a = _
  rw [hL (toConv f)]
  exact mul_left_comm _ _ _

/-- A left coideal on which the regular trace is a multiple of the counit
is contained in the scalar line. -/
theorem scalar_of_regular {V : Submodule k H} (h : Stable V)
    (inv : (antipode k (A := H)) ^ 2 = 1)
    (t : ∀ a ∈ V, (regularCharacter k H).ofConv a =
      counit (R := k) a * (finrank k H : k)) {a : H} (ha : a ∈ V) :
    a = algebraMap k H (counit (R := k) a) := by
  have : Nontrivial H := ⟨0,1,fun e => zero_ne_one (α := k)
    (by simpa using congrArg (Bialgebra.counitAlgHom k H) e)⟩
  have nz : (finrank k H : k) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff k _).mp
  intro f
  have w := regular_leg inv f a
  rw [t _ (h a ha f),leg_counit,t _ ha,← mul_assoc] at w
  rw [map_sub,Algebra.algebraMap_eq_smul_one,map_smul,smul_eq_mul,mul_comm,
    mul_right_cancel₀ nz w,sub_self]

omit [FiniteDimensional k H] [CharZero k] in
theorem Stable.map {V : Submodule k H} (h : Stable V)
    {B : Type*} [Ring B] [HopfAlgebra k B] (q : H →ₐc[k] B) :
    Stable (V.map q.toLinearMap) := by
  rintro _ ⟨a,ha,rfl⟩ f
  refine ⟨_,h _ ha (f ∘ₗ q.toLinearMap),?_⟩
  change _ = slice f (comul (R := k) (q a))
  rw [← CoalgHomClass.map_comp_comul_apply q]
  change q.toLinearMap (slice (f ∘ₗ q.toLinearMap) (comul a)) = slice f (TensorProduct.map q.toLinearMap q.toLinearMap (comul a))
  generalize comul (R := k) a = z
  induction z with
  | tmul x y => simp
  | add x y hx hy => simp only [map_add,hx,hy]

end CatLib.LeftCoideal
