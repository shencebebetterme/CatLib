/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 21:36:10 +08:00
-/
module

public import CatLib.LinearAlgebra.TraceExtremal
public import CatLib.LinearAlgebra.CurveIdentity

/-! # Equality in Hausdorff–Young

For a nonzero input, equality at a single interior exponent is
equivalent to minimal support product, and implies equality at
every exponent. Only the endpoint contraction and Plancherel
are used. See Liu–Palcoux–Wu, Theorem 6.20.
-/

@[expose] public section
noncomputable section
namespace CatLib
open Real
open scoped Classical
attribute [local irreducible] IsPositiveTrace.schatten
set_option maxHeartbeats 600000
variable {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
    {t : A →ₗ[ℂ] ℂ} {u : B →ₗ[ℂ] ℂ} {x : A} {a : ℝ}

theorem IsPositiveTrace.schatten_multiple (ht : IsPositiveTrace t)
    (h : MultipleOfPartial x) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    ht.schatten a x = ht.schatten 0 x * ht.size x ^ a := by
  by_cases n : x = 0
  · rw [n,ht.schatten_zero ha,ht.schatten_zero (by simp),zero_mul]
  obtain ⟨c,v,hv,rfl⟩ := h
  have nc : c ≠ 0 := fun e => n (by rw [e,zero_smul])
  have nv : v ≠ 0 := fun e => n (by rw [e,smul_zero])
  have k := (ht.support_partial_iff v).mpr ⟨1,v,hv,(one_smul _ _).symm⟩
  rw [ht.schatten_partial hv nv (by simp),ht.schatten_partial hv nv (by simp),
    rpow_one,rpow_zero,one_mul] at k
  rw [ht.schatten_smul ha,ht.schatten_smul (by simp),ht.size_smul nc,
    ht.schatten_partial hv nv ha,ht.schatten_partial hv nv (by simp),
    k,rpow_zero,mul_one]

namespace TraceFourier
variable {T : TraceFourier t u}
local notation "p" => T.source.schatten
local notation "q" => T.target.schatten
local notation "Y" => T.transform x

theorem support_of_hausdorff_young (h : T.Bound 1) (n : x ≠ 0)
    (ha : a ∈ Set.Ioo (1/2 : ℝ) 1) (e : q (1-a) Y = p a x) :
    T.source.size x * T.target.size Y = 1 := by
  have k := T.curve_value n (a := a) (by linarith [ha.1]) (sub_pos.mpr ha.2)
  rw [e,div_self (Complex.ofReal_ne_zero.mpr (T.source.schatten_pos _ n).ne')] at k
  exact support_of_interior h n (by constructor <;> linarith [ha.1,ha.2]) k

theorem hausdorff_young_of_support (h : T.Bound 1)
    (e : T.source.size x * T.target.size Y = 1) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    q (1-a) Y = p a x := by
  have n : x ≠ 0 := fun k => zero_ne_one (by rw [k,T.source.size_zero,zero_mul] at e; exact e)
  have m := (T.extremal_iff h n).mpr e
  have k : T.source.size x = (T.target.size Y)⁻¹ := eq_inv_of_mul_eq_one_left e
  rw [T.source.schatten_multiple m.partial_source ha,
    T.target.schatten_multiple m.partial_target (WeightedLp.compl_mem ha),m.forward,
    (T.source.support_partial_iff x).mpr m.partial_source,
    mul_assoc,k,inv_rpow (T.target.size_nonneg _),rpow_sub (T.target.size_pos (T.nonzero n)),
    rpow_one,div_eq_mul_inv,inv_mul_cancel_left₀ (T.target.size_pos (T.nonzero n)).ne']

theorem hausdorff_young_iff (h : T.Bound 1) (n : x ≠ 0) (ha : a ∈ Set.Ioo (1/2 : ℝ) 1) :
    q (1-a) Y = p a x ↔ T.source.size x * T.target.size Y = 1 :=
  ⟨support_of_hausdorff_young h n ha,
    fun e => hausdorff_young_of_support h e ⟨by linarith [ha.1],ha.2.le⟩⟩

end TraceFourier
end CatLib
