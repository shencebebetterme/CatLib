/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:36:28 +08:00
-/
module

public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-! # The centralizer of the coefficient algebra inside a tensor product
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {k K : Type*} [CommRing k] [Ring K] [Algebra k K]
  {A : Type*} [Ring A] [Algebra k A]

open scoped TensorProduct

variable (k K A)

/-- Centralizer of the first tensor factor. -/
abbrev centralizer := Subalgebra.centralizer k (Set.range (fun a : K => a ⊗ₜ[k] (1 : A)))

theorem mem_centralizer (x : K ⊗[k] A) :
    x ∈ centralizer k K A ↔ ∀ a : K, Commute (a ⊗ₜ[k] (1 : A)) x := by
  rw [Subalgebra.mem_centralizer_iff]
  exact ⟨fun h a => h _ ⟨a,rfl⟩, by rintro h _ ⟨a,rfl⟩; exact h a⟩

/-- Tensor the inclusion of the center with the identity. -/
def inclusion : Subalgebra.center k K ⊗[k] A →ₐ[k] K ⊗[k] A :=
  Algebra.TensorProduct.map (Subalgebra.center k K).val (AlgHom.id k A)

variable {k K A} in
theorem inclusion_tmul (a : Subalgebra.center k K) (x : A) :
    inclusion k K A (a ⊗ₜ[k] x) = a.val ⊗ₜ[k] x := rfl

theorem inclusion_mem (x : Subalgebra.center k K ⊗[k] A) :
    inclusion k K A x ∈ centralizer k K A := by
  induction x using TensorProduct.inductionOn with
  | tmul b t =>
    apply (mem_centralizer _ _ _ _).mpr
    intro a
    rw [inclusion_tmul]
    exact show _ * _ = _ * _ by
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        one_mul, mul_one, Subalgebra.mem_center_iff.mp b.property a]
  | add x y hx hy =>
    rw [map_add]
    exact Subalgebra.add_mem _ hx hy

/-- The remaining algebraic step in the base change question. -/
def fromCenter : Subalgebra.center k K ⊗[k] A →ₐ[k] centralizer k K A :=
  (inclusion k K A).codRestrict _ (inclusion_mem k K A)

theorem fromCenter_val (x : Subalgebra.center k K ⊗[k] A) :
    (fromCenter k K A x).val = inclusion k K A x := rfl

end CatLib.ModuleObjects
