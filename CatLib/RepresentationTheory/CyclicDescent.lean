/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 05:13:57 +08:00
-/
module

public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Algebra.Algebra.Hom

/-! # Descent of a representation detected by one matrix coefficient -/

@[expose] public section
noncomputable section
namespace CatLib
open Module

variable {k A B V : Type*} [Field k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    [AddCommGroup V] [Module k V]

/-- A cyclic vector and a functional separating its translates suffice to
descend the entire representation along a surjective algebra map. -/
theorem cyclic_descent (π : A →ₐ[k] B) (surj : Function.Surjective π)
    (ρ : A →ₐ[k] End k V) (v : V) (f : V →ₗ[k] k)
    (cyclic : ∀ w : V, ∃ a, ρ a v = w)
    (separates : ∀ w : V, (∀ a, f (ρ a w) = 0) → w = 0)
    (vanish : ∀ x, π x = 0 → f (ρ x v) = 0) :
    ∃ σ : B →ₐ[k] End k V, ∀ x, σ (π x) = ρ x := by
  have ker : LinearMap.ker π.toLinearMap ≤ LinearMap.ker ρ.toLinearMap := by
    intro x hx
    change π x = 0 at hx
    change ρ x = 0
    apply LinearMap.ext
    intro w
    obtain ⟨a,rfl⟩ := cyclic w
    apply separates
    intro b
    have e := vanish (b*x*a) (by rw [map_mul,map_mul,hx,mul_zero,zero_mul])
    rwa [map_mul,map_mul,End.mul_apply,End.mul_apply] at e
  let g := (π.toLinearMap.liftOfSurjective surj) ⟨ρ.toLinearMap,ker⟩
  have comp (x : A) : g (π x) = ρ x := LinearMap.equivOfSurjective_apply surj ker
  have unit : g 1 = 1 := by simpa using comp 1
  have mul (x y : B) : g (x*y) = g x*g y := by
    obtain ⟨a,rfl⟩ := surj x
    obtain ⟨b,rfl⟩ := surj y
    rw [← map_mul,comp,comp,comp,map_mul]
  exact ⟨AlgHom.ofLinearMap g unit mul,comp⟩

end CatLib
