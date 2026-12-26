/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.GroupTheory.AssociatorCoboundary
/-
Multiplicative cocycles with a coefficient action and their trivial-action specialization.
-/
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs

@[expose] public section
/-! # Multiplicative 3-cocycles -/

namespace groupCohomology

variable {G M : Type*} [Group G] [CommGroup M]

/-- The group of 3-cocycles of a group `G` with coefficients in a commutative group `M`, written
multiplicatively, on which `G` acts by automorphisms through `ρ`: the functions
`ω : G → G → G → M` with
`ω (g₁ * g₂) g₃ g₄ * ω g₁ g₂ (g₃ * g₄) = ω g₁ g₂ g₃ * ω g₁ (g₂ * g₃) g₄ * ρ g₁ (ω g₂ g₃ g₄)`
for all `g₁ g₂ g₃ g₄`, under pointwise multiplication. This is the kernel of the differential
of the standard complex of `G` with coefficients in `M`, in multiplicative notation.

See more: egno-tensor-categories p.61
See more: egno-tensor-categories p.25 -/
def mulCocyclesOf₃ (ρ : G →* MulAut M) : Subgroup (G → G → G → M) where
  carrier := {ω | ∀ g₁ g₂ g₃ g₄ : G,
    ω (g₁ * g₂) g₃ g₄ * ω g₁ g₂ (g₃ * g₄) =
      ω g₁ g₂ g₃ * ω g₁ (g₂ * g₃) g₄ * ρ g₁ (ω g₂ g₃ g₄)}
  mul_mem' := by
    intro ω ω' h h' g₁ g₂ g₃ g₄
    simp only [Pi.mul_apply, map_mul]
    calc ω (g₁ * g₂) g₃ g₄ * ω' (g₁ * g₂) g₃ g₄ * (ω g₁ g₂ (g₃ * g₄) * ω' g₁ g₂ (g₃ * g₄))
        = ω (g₁ * g₂) g₃ g₄ * ω g₁ g₂ (g₃ * g₄) *
            (ω' (g₁ * g₂) g₃ g₄ * ω' g₁ g₂ (g₃ * g₄)) := mul_mul_mul_comm _ _ _ _
      _ = ω g₁ g₂ g₃ * ω g₁ (g₂ * g₃) g₄ * ρ g₁ (ω g₂ g₃ g₄) *
            (ω' g₁ g₂ g₃ * ω' g₁ (g₂ * g₃) g₄ * ρ g₁ (ω' g₂ g₃ g₄)) := by rw [h, h']
      _ = ω g₁ g₂ g₃ * ω' g₁ g₂ g₃ * (ω g₁ (g₂ * g₃) g₄ * ω' g₁ (g₂ * g₃) g₄) *
            (ρ g₁ (ω g₂ g₃ g₄) * ρ g₁ (ω' g₂ g₃ g₄)) := by
          rw [mul_mul_mul_comm (ω g₁ g₂ g₃ * ω g₁ (g₂ * g₃) g₄),
            mul_mul_mul_comm (ω g₁ g₂ g₃)]
  one_mem' := by
    intro g₁ g₂ g₃ g₄
    simp only [Pi.one_apply, mul_one, map_one]
  inv_mem' := by
    intro ω h g₁ g₂ g₃ g₄
    simp only [Pi.inv_apply, map_inv]
    rw [← mul_inv, ← mul_inv, ← mul_inv, h]

end groupCohomology

namespace CatLib

variable {G H M : Type*} [Group G] [Group H] [CommGroup M]

/-- The subgroup of associator cocycles for the trivial coefficient action. -/
def associatorCocycles (G M : Type*) [Group G] [CommGroup M] : Subgroup (G → G → G → M) :=
  groupCohomology.mulCocyclesOf₃ (1 : G →* MulAut M)

theorem mem_associatorCocycles {ω : G → G → G → M} :
    ω ∈ associatorCocycles G M ↔ IsAssociatorCocycle ω :=
  Iff.rfl

/-- Pull back the associator with the grading. -/
def associatorCocycles.comap (f : H →* G) (ω : associatorCocycles G M) :
    associatorCocycles H M :=
  ⟨fun a b c => ω.1 (f a) (f b) (f c), (mem_associatorCocycles.mp ω.2).comap f⟩

namespace IsAssociatorCocycle

variable {ω η : G → G → G → M}

theorem mul (h : IsAssociatorCocycle ω) (h' : IsAssociatorCocycle η) :
    IsAssociatorCocycle (ω * η) :=
  (associatorCocycles G M).mul_mem h h'

theorem inv (h : IsAssociatorCocycle ω) : IsAssociatorCocycle ω⁻¹ :=
  (associatorCocycles G M).inv_mem h

theorem map_one_one_one (h : IsAssociatorCocycle ω) : ω 1 1 1 = 1 := by
  simpa using (h.unit_scalars 1 1).symm

theorem map_one_mid (h : IsAssociatorCocycle ω) (g g' : G) :
    ω g 1 g' = ω g 1 1 * ω 1 1 g' := by
  calc
    _ = ω g 1 g' * (ω 1 1 g')⁻¹ * ω 1 1 g' := (inv_mul_cancel_right _ _).symm
    _ = _ := by rw [h.unit_scalars]

end IsAssociatorCocycle
end CatLib
