/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:41:02 +08:00
-/
module

public import CatLib.AlgebraicGeometry.SmallExtension
public import Mathlib.Algebra.DualNumber

/-!
# Tangent surjectivity by dual numbers

For an affine parametrization the differential is surjective exactly when
every `k[ε] / (ε²)`-point above the image point lifts over the specified parameter.
In particular one may apply a deformation calculation stated directly over dual numbers.
-/

@[expose] public section

namespace CatLib.Affine

open TrivSqZeroExt

variable {k A B : Type*} [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

/-- The universal differential to `m / m²` is onto. -/
theorem differentialAt_surjective (x : A →ₐ[k] k) : Function.Surjective (differentialAt x) := by
  intro v
  obtain ⟨a, rfl⟩ := (RingHom.ker x).toCotangent_surjective v
  have ha : x a = 0 := a.property
  have e : centered x a = a := Subtype.ext (by simp [centered, ha])
  exact ⟨a, by simp [differentialAt, e]⟩

/-- Reduction `k[ε] / (ε²) → k`. -/
abbrev residueDual (k : Type*) [Field k] : DualNumber k →ₐ[k] k := fstHom k k k

theorem small_dual : IsSmallAt (residueDual k) (AlgHom.id k k) := by
  intro u v hu hv
  change u.fst = 0 at hu
  change v.fst = 0 at hv
  ext <;> simp [hu, hv]

/-- First-order deformations of `e ∘ f` are induced by first-order variations of `e`. -/
def LiftsDualPoints (f : A →ₐ[k] B) (e : B →ₐ[k] k) : Prop :=
  ∀ p : A →ₐ[k] DualNumber k, (residueDual k).comp p = e.comp f →
    ∃ q : B →ₐ[k] DualNumber k, (residueDual k).comp q = e ∧ q.comp f = p

/-- Lifting dual numbers implies surjectivity of the tangent map, even for a
singular parameter space. -/
theorem LiftsDualPoints.tangentSurjective {f : A →ₐ[k] B} {e : B →ₐ[k] k}
    (h : LiftsDualPoints f e) : TangentSurjective f e := by
  intro d
  let i : k →ₐ[k] DualNumber k := inlAlgHom k k k
  let v : k →ₗ[k] DualNumber k := inrHom k k
  obtain ⟨p, hp, dp⟩ := small_dual.adjust (i.comp (e.comp f)) (e := e.comp f) rfl
    (v.comp d) (fun _ => rfl)
  obtain ⟨q, hq, hqp⟩ := h p hp
  obtain ⟨l, hl, _⟩ := small_dual.difference q (i.comp e) hq (x := e) rfl
  refine ⟨(sndHom k k).comp l, ?_⟩
  apply LinearMap.ext
  intro t
  obtain ⟨a, rfl⟩ := differentialAt_surjective (e.comp f) t
  change (l (cotangentMap f e (differentialAt (e.comp f) a))).snd = _
  rw [cotangentMap_differentialAt, hl, show q (f a) = p a from DFunLike.congr_fun hqp a, dp]
  change (inl (e (f a)) + inr (d (differentialAt (e.comp f) a)) - inl (e (f a)) :
    DualNumber k).snd = _
  simp

/-- The dual-number criterion needs no smoothness in either direction. -/
theorem tangentSurjective_iff_liftsDualPoints (f : A →ₐ[k] B) (e : B →ₐ[k] k) :
    TangentSurjective f e ↔ LiftsDualPoints f e := by
  refine ⟨?_, LiftsDualPoints.tangentSurjective⟩
  intro h p hp
  let i : k →ₐ[k] DualNumber k := inlAlgHom k k k
  obtain ⟨d, hd, hz⟩ := small_dual.difference p (i.comp (e.comp f)) hp (x := e.comp f) rfl
  obtain ⟨r, hr⟩ := h.retraction
  obtain ⟨q, hq, eq⟩ := small_dual.adjust (i.comp e) (e := e) rfl (d.comp r) (fun _ => hz _)
  refine ⟨q, hq, ?_⟩
  ext1 a
  rw [AlgHom.comp_apply, eq, LinearMap.comp_apply, hr, hd]
  exact add_sub_cancel _ _

end CatLib.Affine
