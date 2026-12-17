/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:37:41 +08:00
-/
module

public import CatLib.AlgebraicGeometry.Differential
public import Mathlib.RingTheory.Smooth.Basic

/-!
# Lifting a prescribed deformation through a small extension

Let `f : A →ₐ[k] B` parametrize an orbit, with `B` formally smooth. Suppose the
tangent map is surjective at `e`. Over a small extension `R → S` the discrepancy
between a prescribed point and any lifted parameter is a derivation at `e ∘ f`.
Pulling it back along a retraction of the cotangent map corrects the parameter.

The argument works for an arbitrary square-zero kernel killed by the maximal
ideal at the residue point. No finiteness or characteristic assumption is needed.
-/

@[expose] public section

namespace CatLib.Affine

variable {k A B R S : Type*} [Field k] [CommRing A] [CommRing B] [CommRing R] [CommRing S]
  [Algebra k A] [Algebra k B] [Algebra k R] [Algebra k S]

/-- The kernel of `π` is killed by the ideal of the point `s ∘ π`. -/
def IsSmallAt (π : R →ₐ[k] S) (s : S →ₐ[k] k) : Prop :=
  ∀ u v, s (π u) = 0 → π v = 0 → u * v = 0

variable {π : R →ₐ[k] S} {s : S →ₐ[k] k}

theorem IsSmallAt.ker_sq (h : IsSmallAt π s) : RingHom.ker π ^ 2 = ⊥ := by
  rw [pow_two, eq_bot_iff]
  apply Ideal.mul_le.mpr
  intro u hu v hv
  exact h u v (by rw [RingHom.mem_ker.mp hu, map_zero]) hv

/-- The difference of two lifts factors linearly through `m / m²`. -/
theorem IsSmallAt.difference (h : IsSmallAt π s) (p q : A →ₐ[k] R)
    (hpq : π.comp p = π.comp q) {x : A →ₐ[k] k} (hx : s.comp (π.comp q) = x) :
    ∃ d : (RingHom.ker x).Cotangent →ₗ[k] R,
      (∀ a, d (differentialAt x a) = p a - q a) ∧ (∀ v, π (d v) = 0) := by
  have same (a : A) : π (p a - q a) = 0 := by
    rw [map_sub, sub_eq_zero]; exact DFunLike.congr_fun hpq a
  let u : RingHom.ker x →ₗ[k] R :=
    (p.toLinearMap - q.toLinearMap).comp ((RingHom.ker x).subtype.restrictScalars k)
  have zero (a b : RingHom.ker x) : u (a * b) = 0 := by
    have e₁ := h (p a) (p b - q b) (by
      change (s.comp (π.comp p)) a = 0
      rw [hpq, hx]; exact a.property) (same b)
    have e₂ := h (q b) (p a - q a) (by
      change (s.comp (π.comp q)) b = 0
      rw [hx]; exact b.property) (same a)
    change p (a.val * b.val) - q (a.val * b.val) = 0
    rw [map_mul, map_mul]
    calc
      _ = p a * (p b - q b) + q b * (p a - q a) := by ring
      _ = 0 := by rw [e₁, e₂, add_zero]
  refine ⟨Ideal.Cotangent.lift u zero, ?_, ?_⟩
  · intro a
    change p (a - algebraMap k A (x a)) - q (a - algebraMap k A (x a)) = _
    simp
  · intro v
    obtain ⟨a, rfl⟩ := (RingHom.ker x).toCotangent_surjective v
    exact same a

/-- Add a derivation in the small kernel to an algebra map. -/
theorem IsSmallAt.adjust (h : IsSmallAt π s) (q : B →ₐ[k] R) {e : B →ₐ[k] k}
    (he : s.comp (π.comp q) = e) (d : (RingHom.ker e).Cotangent →ₗ[k] R)
    (hd : ∀ v, π (d v) = 0) :
    ∃ q' : B →ₐ[k] R, π.comp q' = π.comp q ∧ ∀ b, q' b = q b + d (differentialAt e b) := by
  have prod (b : B) (v : (RingHom.ker e).Cotangent) :
      q b * d v = e b • d v := by
    have eq := h (q b - algebraMap k R (e b)) (d v) (by
      rw [map_sub, π.commutes, map_sub, s.commutes, Algebra.algebraMap_self_apply]
      change (s.comp (π.comp q)) b - e b = 0
      rw [he, sub_self]) (hd v)
    rwa [sub_mul, sub_eq_zero, ← Algebra.smul_def] at eq
  let q' := AlgHom.ofLinearMap (q.toLinearMap + d.comp (differentialAt e)) (by simp) (by
    intro a b
    change q (a * b) + d (differentialAt e (a * b)) =
      (q a + d (differentialAt e a)) * (q b + d (differentialAt e b))
    have hz := h (d (differentialAt e a)) (d (differentialAt e b))
      (by rw [hd, map_zero]) (hd _)
    rw [map_mul, differentialAt_mul, map_add, map_smul, map_smul, add_mul, mul_add,
      mul_add, hz, add_zero, mul_comm (d _) (q b), prod, prod]
    abel)
  refine ⟨q', ?_, fun _ => rfl⟩
  ext b
  change π (q b + d (differentialAt e b)) = π (q b)
  rw [map_add, hd, add_zero]

/-- Surjectivity of the tangent map lifts the parameter `g` while fixing the entire
prescribed deformation `p`, not just its residue. -/
theorem TangentSurjective.lift_small [Algebra.FormallySmooth k B]
    {f : A →ₐ[k] B} {e : B →ₐ[k] k} (ht : TangentSurjective f e)
    (h : IsSmallAt π s) (hπ : Function.Surjective π)
    (p : A →ₐ[k] R) (g : B →ₐ[k] S) (he : s.comp g = e) (hpg : π.comp p = g.comp f) :
    ∃ u : B →ₐ[k] R, π.comp u = g ∧ u.comp f = p := by
  have hn : IsNilpotent (RingHom.ker π) := ⟨2, h.ker_sq⟩
  let q := Algebra.FormallySmooth.liftOfSurjective g π hπ hn
  have eq : π.comp q = g := AlgHom.ext fun a =>
    Algebra.FormallySmooth.liftOfSurjective_apply g π hπ hn a
  obtain ⟨d, hd, hzero⟩ := h.difference p (q.comp f) (by rw [← AlgHom.comp_assoc, eq, hpg])
    (x := e.comp f) (by rw [← AlgHom.comp_assoc π, eq, ← AlgHom.comp_assoc, he])
  obtain ⟨r, hr⟩ := ht.retraction
  obtain ⟨u, hu, eu⟩ := h.adjust q (e := e) (by rw [eq, he]) (d.comp r) (fun _ => hzero _)
  refine ⟨u, hu.trans eq, ?_⟩
  ext a
  rw [AlgHom.comp_apply, eu, LinearMap.comp_apply, hr, hd, AlgHom.comp_apply, add_sub_cancel]

end CatLib.Affine
