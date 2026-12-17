/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:25:55 +08:00
-/
module

public import CatLib.AlgebraicGeometry.EulerDerivation
public import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Tangent vectors extending to vector fields

At a rational point `x` with maximal ideal `m`, a tangent vector is a functional
on `m / m²`. If every vector extends to a derivation preserving `J`, we can lift
the identity on `m / m²` to an Euler derivation taking `J` into `mJ`.
-/

@[expose] public section

namespace CatLib.Affine

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

/-- At a rational point `x`, the action of `a` on `m / m²` is scalar multiplication by `x a`. -/
theorem cotangent_smul (x : A →ₐ[k] k) (a : A) (v : (RingHom.ker x).Cotangent) :
    a • v = x a • v := by
  have h : a - algebraMap k A (x a) ∈ RingHom.ker x := by
    rw [RingHom.mem_ker, map_sub, x.commutes, Algebra.algebraMap_self_apply, sub_self]
  simpa only [sub_smul, sub_eq_zero, algebraMap_smul] using
    Ideal.Cotangent.smul_eq_zero_of_mem h v

/-- At a `k`-point of a Noetherian affine `k`-scheme, `m / m²` is finite over `k`. -/
theorem finite_cotangent [IsNoetherianRing A] (x : A →ₐ[k] k) :
    Module.Finite k (RingHom.ker x).Cotangent := by
  let V := (RingHom.ker x).Cotangent
  have hf : Module.Finite A V := by unfold V; infer_instance
  obtain ⟨s, hs⟩ := hf.fg_top
  refine ⟨s, top_unique ?_⟩
  intro v hvtop
  clear hvtop
  have hv : v ∈ Submodule.span A (s : Set V) := hs.symm ▸ Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem w hw => exact Submodule.subset_span hw
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul a w _ hw => rw [cotangent_smul x]; exact Submodule.smul_mem _ _ hw

/-- All tangent vectors at `x` lift to algebraic vector fields on `Spec A`
preserving the ideal `J`. For a group action these fields come from infinitesimal
group elements, and `J` is the ideal of the orbit closure. -/
def HasTangentLifts (x : A →ₐ[k] k) (J : Ideal A) : Prop :=
  ∀ d : (RingHom.ker x).Cotangent →ₗ[k] k,
    ∃ D : Derivation k A A, (∀ a ∈ J, D a ∈ J) ∧
      ∀ a : RingHom.ker x, x (D a) = d ((RingHom.ker x).toCotangent a)

/-- Form the Euler field `∑ i, uᵢ Dᵢ` from lifts of dual bases. -/
theorem HasTangentLifts.exists_euler [IsNoetherianRing A]
    {x : A →ₐ[k] k} {J : Ideal A} (h : HasTangentLifts x J) :
    ∃ D : Derivation k A A, IsEulerAt D (RingHom.ker x) ∧
      ∀ a ∈ J, D a ∈ RingHom.ker x * J := by
  classical
  let m := RingHom.ker x
  have := finite_cotangent x
  let b := Module.finBasis k m.Cotangent
  choose u hu using fun i => m.toCotangent_surjective (b i)
  choose δ hδ eδ using fun i => h (b.coord i)
  let D : Derivation k A A := ∑ i, (u i : A) • δ i
  have evalD (a : A) : D a = ∑ i, (u i : A) * δ i a := by
    change ((∑ i, (u i : A) • δ i : Derivation k A A) : A →ₗ[k] A) a = _
    rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply]
    rfl
  refine ⟨D, ?_, ?_⟩
  · intro a ha
    let z : m := ⟨a, ha⟩
    let w : m := ∑ i, δ i a • u i
    have he : (w : A) = D a := by
      rw [evalD]
      simp [w, mul_comm]
    have hw : m.toCotangent w = m.toCotangent z := by
      unfold w
      rw [map_sum]
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (b.sum_repr (m.toCotangent z))
      rw [map_smul, hu, cotangent_smul x, show x (δ i a) = _ from eδ i z]
      rfl
    rw [← he]
    exact m.toCotangent_eq.mp hw
  · intro a ha
    rw [evalD]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_mul (u i).property (hδ i a ha)

/-- Every prime through `x` contains `J` if `J` vanishes at `x` and is preserved
by lifts of all tangent directions. -/
theorem HasTangentLifts.le_prime [IsNoetherianRing A] [CharZero k]
    {x : A →ₐ[k] k} {J q : Ideal A} (h : HasTangentLifts x J)
    (hJ : J ≤ RingHom.ker x) (hq : q.IsPrime) (hqx : q ≤ RingHom.ker x) : J ≤ q := by
  obtain ⟨D, he, hD⟩ := h.exists_euler
  exact he.le_prime (RingHom.ker_ne_top x) hJ hD hq hqx

end CatLib.Affine
