/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:34:10 +08:00
-/
module

public import CatLib.HopfAlgebra.Coalgebra
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.LinearAlgebra.Projection

/-! # The antipode of a finite-dimensional bialgebra is bijective

EGNO 5.3.15. We project onto a stabilized image of the antipode. Instead of
replacing the bialgebra by each successive image, we compare this projection
and the identity as algebra maps. The two ways of contracting the triple
coproduct in the book are the uniqueness of a convolution inverse. Repeating
this cancellation descends from agreement on the stable image to agreement
on the whole algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib
open HopfAlgebra WithConv LinearMap
open scoped RingTheory.LinearMap

variable {k H B : Type*} [Field k] [Ring H] [HopfAlgebra k H] [Ring B] [Algebra k B]

/-- Two algebra maps agreeing on the image of the antipode coincide.
They are both convolution inverses of their common composite with the antipode. -/
theorem algHom_ext_of_antipode (f g : H →ₐ[k] B)
    (h : ∀ x, f (antipode k x) = g (antipode k x)) : f = g := by
  let i := toConv (LinearMap.id : H →ₗ[k] H)
  let s := toConv (antipode k (A := H))
  let F := f.convPostcomp (C := H)
  let G := g.convPostcomp (C := H)
  have eq : F s = G s := WithConv.ext (LinearMap.ext h)
  have left : F i * F s = 1 := by
    rw [← map_mul, show i * s = 1 from LinearMap.id_mul_antipode, map_one]
  have right : F s * G i = 1 := by
    rw [eq, ← map_mul, show s * i = 1 from LinearMap.antipode_mul_id, map_one]
  exact AlgHom.ext fun x => congrArg (fun a => a.ofConv x) (left_inv_eq_right_inv left right)

/-- Iterate the cancellation. Passing to the opposite algebra at each step
accounts for the reversal of multiplication by the antipode. -/
theorem algHom_ext_of_antipode_pow (n : ℕ) (f g : H →ₐ[k] B)
    (h : ∀ x, f ((antipode k ^ n) x) = g ((antipode k ^ n) x)) : f = g := by
  induction n generalizing B with
  | zero => exact AlgHom.ext fun x => by simpa using h x
  | succ n ih =>
    have e : (AlgHom.op f).comp (antipodeAlgHomOp k H) =
        (AlgHom.op g).comp (antipodeAlgHomOp k H) := by
      apply ih
      intro x
      rw [pow_succ'] at h
      exact congrArg MulOpposite.op (h x)
    exact algHom_ext_of_antipode f g fun x =>
      MulOpposite.op_injective (DFunLike.congr_fun e x)

section Fitting

/-- If the range and kernel of an algebra endomorphism are complementary,
the linear projection onto the range is multiplicative. -/
def rangeProjection (f : B →ₐ[k] B)
    (h : IsCompl (range f.toLinearMap) (ker f.toLinearMap)) : B →ₐ[k] B := by
  let p := range f.toLinearMap
  let q := ker f.toLinearMap
  let P := p.projection q h
  have mem (x) : P x ∈ p := Submodule.projection_apply_mem h x
  have fixed (x) : f (P x) = f x := by
    have hx : x - P x ∈ q := by
      rw [show x - P x = q.projection p h.symm x from
        (Submodule.projection_eq_self_sub_projection h x).symm]
      exact Submodule.projection_apply_mem h.symm x
    have hx' : f (x - P x) = 0 := hx
    exact (sub_eq_zero.mp ((map_sub f x (P x)).symm.trans hx')).symm
  refine AlgHom.ofLinearMap P (Submodule.projection_apply_of_mem_left h ⟨1, map_one f⟩) ?_
  intro x y
  have mul : P x * P y ∈ p := by
    obtain ⟨a, ha⟩ := mem x
    obtain ⟨b, hb⟩ := mem y
    exact ⟨a * b, (map_mul f a b).trans (congrArg₂ (· * ·) ha hb)⟩
  apply LinearMap.disjoint_ker_iff_injOn.mp h.disjoint (mem _) mul
  change f (P (x * y)) = f (P x * P y)
  rw [fixed, map_mul, map_mul, fixed, fixed]

theorem rangeProjection_mem (f : B →ₐ[k] B)
    (h : IsCompl (range f.toLinearMap) (ker f.toLinearMap)) (x : B) :
    rangeProjection f h x ∈ range f.toLinearMap :=
  Submodule.projection_apply_mem h x

@[simp] theorem rangeProjection_apply (f : B →ₐ[k] B)
    (h : IsCompl (range f.toLinearMap) (ker f.toLinearMap)) (x : B) :
    rangeProjection f h (f x) = f x :=
  Submodule.projection_apply_of_mem_left h ⟨x, rfl⟩

end Fitting

/-- Even powers preserve the order of multiplication. -/
def antipodeEvenPower (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] (n : ℕ) :
    H →ₐ[k] H := by
  let S := antipode k (A := H)
  refine AlgHom.ofLinearMap ((S ^ 2) ^ n) ?_ ?_
  · induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, pow_two, Module.End.mul_apply]
      simp [S]
  · intro x y
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih]
      simp only [pow_two, Module.End.mul_apply, S, antipode_mul_antidistrib]

/-- EGNO 5.3.15. The antipode of every finite-dimensional bialgebra with
antipode is invertible. No restriction on the characteristic is needed. -/
theorem finite_antipode_bijective (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] : HasBijectiveAntipode k H := by
  let S := antipode k (A := H)
  obtain ⟨n, hn, hnpos⟩ := ((LinearMap.eventually_isCompl_ker_pow_range_pow (S ^ 2)).and
    (Filter.eventually_ge_atTop 1)).exists
  let f := antipodeEvenPower k H n
  have h : IsCompl (range f.toLinearMap) (ker f.toLinearMap) := hn.symm
  have eq : rangeProjection f h = AlgHom.id k H := by
    apply algHom_ext_of_antipode_pow (2 * n)
    intro x
    rw [pow_mul]
    exact rangeProjection_apply f h x
  have surj : Function.Surjective S := by
    intro x
    have hx := rangeProjection_mem f h x
    rw [eq] at hx
    obtain ⟨y, hy⟩ := hx
    change ((S ^ 2) ^ n) y = x at hy
    rw [← pow_mul] at hy
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show 2 * n ≠ 0 by omega)
    rw [hm, pow_succ', Module.End.mul_apply] at hy
    exact ⟨(S ^ m) y, hy⟩
  exact ⟨LinearMap.injective_iff_surjective.mpr surj, surj⟩

end CatLib
