/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:24:58 +08:00
-/
module

public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Algebra.Algebra.Hom

@[expose] public section
/-! # Descent of algebra maps along a surjection

This applies also to noncommutative algebras. -/

namespace AlgHom

variable {k A B C : Type*} [CommRing k] [Ring A] [Ring B] [Ring C]
  [Algebra k A] [Algebra k B] [Algebra k C]
  {π : A →ₐ[k] B} (hπ : Function.Surjective π) (f : A →ₐ[k] C)
  (h : ∀ a, π a = 0 → f a = 0)

/-- Factor a map of algebras through any surjection whose kernel it annihilates. -/
noncomputable def descend : B →ₐ[k] C :=
  let hf : LinearMap.ker π.toLinearMap ≤ LinearMap.ker f.toLinearMap := fun {a} => h a
  let g := π.toLinearMap.liftOfSurjective hπ ⟨f.toLinearMap, hf⟩
  have hgf : ∀ x, g (π x) = f x := fun _ => LinearMap.equivOfSurjective_apply (f := π.toLinearMap) hπ hf
  AlgHom.ofLinearMap g (by rw [← map_one π, hgf, map_one]) fun x y => by
    obtain ⟨x, rfl⟩ := hπ x
    obtain ⟨y, rfl⟩ := hπ y
    rw [← map_mul π, hgf, hgf, hgf, map_mul]

@[simp] theorem descend_apply (x : A) : descend hπ f h (π x) = f x := by
  let hf : LinearMap.ker π.toLinearMap ≤ LinearMap.ker f.toLinearMap := fun {a} => h a
  exact LinearMap.equivOfSurjective_apply (f := π.toLinearMap) hπ hf

end AlgHom
