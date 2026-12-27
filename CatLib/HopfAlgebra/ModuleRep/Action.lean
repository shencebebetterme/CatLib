/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Module.Equiv.Basic

@[expose] public section
/-!
# The module defined by an algebra action

A type synonym retains the algebra map in the module type. This allows
different actions on the same underlying vector space to coexist.
-/

namespace CatLib.ModuleRep
variable {k A V : Type*} [CommRing k] [Ring A] [Algebra k A] [AddCommGroup V] [Module k V]

/-- The `k`-module `V`, regarded as a module over the algebra `A` through a representation
`ρ : A →ₐ[k] Module.End k V`: the element `a` acts as the endomorphism `ρ a`. -/
def Action (_ρ : A →ₐ[k] Module.End k V) : Type _ := V

namespace Action

variable (ρ : A →ₐ[k] Module.End k V)

/-- The addition of `V`. -/
instance : AddCommGroup (Action ρ) :=
  inferInstanceAs (AddCommGroup V)

/-- The scalar multiplication of `V`. -/
instance : Module k (Action ρ) :=
  inferInstanceAs (Module k V)

/-- The action of `A` through `ρ`. -/
instance : Module A (Action ρ) :=
  Module.compHom V (ρ : A →+* Module.End k V)

/-- The identity map from `V` to the module `Action ρ`. -/
def of : V ≃ₗ[k] Action ρ :=
  LinearEquiv.refl k V

/-- An element `a` of `A` acts on `Action ρ` as `ρ a`. -/
theorem smul_def (a : A) (v : Action ρ) : a • v = ρ a v :=
  rfl

/-- An element `a` of `A` acts on `Action ρ` as `ρ a`. -/
@[simp]
theorem smul_of (a : A) (v : V) : a • of ρ v = of ρ (ρ a v) :=
  rfl

/-- The action of `A` is compatible with the scalar multiplication. -/
instance : IsScalarTower k A (Action ρ) where
  smul_assoc c a v := by
    rw [smul_def, smul_def, map_smul]
    rfl

end Action

end CatLib.ModuleRep
