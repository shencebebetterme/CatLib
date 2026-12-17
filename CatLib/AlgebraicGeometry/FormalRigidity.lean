/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:39:13 +08:00
-/
module

public import CatLib.AlgebraicGeometry.SmallExtension
public import Mathlib.RingTheory.AdicCompletion.RingHom

/-!
# Formal rigidity of a parametrized family

Let `Spec B → Spec A` have surjective tangent map at the parameter `e`, with
`B` formally smooth over `k`. Every deformation of the image point over a
complete augmented algebra lifts to a formal family of parameters through `e`.
Taking the universal deformation at finite orders also shows that `ker f` is
contained in every power of the point ideal.
-/

@[expose] public section
noncomputable section

namespace CatLib.Affine

variable {k A B R : Type*} [Field k] [CommRing A] [CommRing B] [CommRing R]
  [Algebra k A] [Algebra k B] [Algebra k R]

namespace Thickening

variable (x : R →ₐ[k] k)

/-- The `n`-th infinitesimal quotient of `R` at `x`. -/
abbrev modPow (n : ℕ) := Ideal.Quotient.mkₐ k (RingHom.ker x ^ n)

/-- Transition between two infinitesimal neighbourhoods. -/
abbrev reduce {m n : ℕ} (h : m ≤ n) :=
  Ideal.Quotient.factorₐ k (Ideal.pow_le_pow_right (I := RingHom.ker x) h)

/-- The point `x` factors through each positive-order quotient. -/
def residue (n : ℕ) (hn : n ≠ 0) : R ⧸ RingHom.ker x ^ n →ₐ[k] k :=
  Ideal.Quotient.liftₐ _ x (Ideal.pow_le_self hn)

theorem residue_reduce {m n : ℕ} (h : m ≤ n) (hm : m ≠ 0) (hn : n ≠ 0) :
    (residue x m hm).comp (reduce x h) = residue x n hn := by
  apply AlgHom.ext
  intro a
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  rfl

/-- Successive quotients have small kernel `mⁿ / mⁿ⁺¹`. -/
theorem small {n : ℕ} (hn : n ≠ 0) :
    IsSmallAt (reduce x n.le_succ) (residue x n hn) := by
  intro u v hu hv
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective v
  have ha : a ∈ RingHom.ker x := hu
  have hb : b ∈ RingHom.ker x ^ n := Ideal.Quotient.eq_zero_iff_mem.mp hv
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, pow_succ']
  exact Ideal.mul_mem_mul ha hb

theorem reduce_surjective {m n : ℕ} (h : m ≤ n) : Function.Surjective (reduce x h) := by
  intro a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact ⟨modPow x n b, rfl⟩

end Thickening

open Thickening

variable [Algebra.FormallySmooth k B] {f : A →ₐ[k] B} {e : B →ₐ[k] k}

/-- All finite-order lifts can be chosen compatibly with the preceding orders. -/
theorem TangentSurjective.compatible_lifts (ht : TangentSurjective f e)
    (x : R →ₐ[k] k) (p : A →ₐ[k] R) (hp : x.comp p = e.comp f) :
    ∃ g : (n : ℕ) → B →ₐ[k] R ⧸ RingHom.ker x ^ n,
      (∀ n, (g n).comp f = (modPow x n).comp p) ∧
      (∀ n (hn : n ≠ 0), (residue x n hn).comp (g n) = e) ∧
      ∀ {m n : ℕ} (h : m ≤ n), (reduce x h).comp (g n) = g m := by
  let L (n : ℕ) := {u : B →ₐ[k] R ⧸ RingHom.ker x ^ n //
    u.comp f = (modPow x n).comp p ∧ ∀ hn : n ≠ 0, (residue x n hn).comp u = e}
  have h0 : Subsingleton (R ⧸ RingHom.ker x ^ 0) := by simp
  let init : L 0 := ⟨(Algebra.ofId k (R ⧸ RingHom.ker x ^ 0)).comp e,
    Subsingleton.elim _ _, fun hn => (hn rfl).elim⟩
  have step (n : ℕ) (u : L n) : ∃ v : L (n+1), (reduce x n.le_succ).comp v.val = u.val := by
    by_cases hn : n = 0
    · subst n
      let q := (Algebra.ofId k (R ⧸ RingHom.ker x ^ 1)).comp e
      refine ⟨⟨q, ?_, ?_⟩, Subsingleton.elim _ _⟩
      · ext a
        change algebraMap k _ (e (f a)) = Ideal.Quotient.mk _ (p a)
        have ha : x (p a) = e (f a) := DFunLike.congr_fun hp a
        rw [← ha, ← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq]
        rw [pow_one, RingHom.mem_ker, map_sub, x.commutes, Algebra.algebraMap_self_apply, sub_self]
      · intro h
        ext b
        exact (residue x 1 h).commutes (e b)
    · obtain ⟨v, hv, hvf⟩ := ht.lift_small (small x hn) (reduce_surjective x n.le_succ)
        ((modPow x (n+1)).comp p) u.val (u.property.2 hn) (by rw [u.property.1]; rfl)
      refine ⟨⟨v, hvf, fun h => ?_⟩, hv⟩
      rw [← residue_reduce x n.le_succ hn h, AlgHom.comp_assoc, hv, u.property.2 hn]
  choose stepFn hnext using step
  let seq : ∀ n, L n := Nat.rec init stepFn
  refine ⟨fun n => (seq n).val, fun n => (seq n).property.1, fun n => (seq n).property.2, ?_⟩
  intro m n h
  induction n, h using Nat.le_induction with
  | base =>
    ext a
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective ((seq m).val a)
    rw [AlgHom.comp_apply, ← hb]
    rfl
  | succ n h ih =>
    have hs : (reduce x n.le_succ).comp (seq (n+1)).val = (seq n).val := hnext n (seq n)
    simp only [reduce] at hs ih ⊢
    rw [← Ideal.Quotient.factorₐ_comp k
      (Ideal.pow_le_pow_right n.le_succ) (Ideal.pow_le_pow_right h), AlgHom.comp_assoc, hs, ih]

/-- Formal rigidity over every complete augmented algebra. If `p` reduces to the
image of `e`, there is a parameter `u` reducing to `e` with `u ∘ f = p`. -/
theorem TangentSurjective.formal_lift (ht : TangentSurjective f e)
    (x : R →ₐ[k] k) [IsAdicComplete (RingHom.ker x) R]
    (p : A →ₐ[k] R) (hp : x.comp p = e.comp f) :
    ∃ u : B →ₐ[k] R, x.comp u = e ∧ u.comp f = p := by
  obtain ⟨g, hgf, hge, hc⟩ := ht.compatible_lifts x p hp
  let u := IsAdicComplete.liftAlgHom (RingHom.ker x) g hc
  have hu (n : ℕ) : (modPow x n).comp u = g n :=
    IsAdicComplete.mkₐ_comp_liftAlgHom _ _ hc n
  refine ⟨u, ?_, ?_⟩
  · rw [← hge 1 one_ne_zero, ← hu]
    rfl
  · apply IsAdicComplete.algHom_ext (RingHom.ker x)
    intro n
    rw [← AlgHom.comp_assoc, hu, hgf]

/-- Apply the lifting theorem to the identity at all finite orders. -/
theorem TangentSurjective.ker_le_pow (ht : TangentSurjective f e) (n : ℕ) :
    RingHom.ker f ≤ RingHom.ker (e.comp f) ^ n := by
  obtain ⟨g, hfg, _⟩ := ht.compatible_lifts (e.comp f) (AlgHom.id k A) rfl
  intro a ha
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change (modPow (e.comp f) n).comp (AlgHom.id k A) a = 0
  rw [← hfg, AlgHom.comp_apply, RingHom.mem_ker.mp ha, map_zero]

end CatLib.Affine
