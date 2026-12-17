/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:16:15 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.Abelian
public import CatLib.TensorCategory.FiniteTensor
public import Mathlib.Algebra.Category.ModuleCat.Simple

/-! # The character of the left integral line (EGNO §6.5)

Only an augmented algebra and the dimension of its left integral space enter
this construction. Right multiplication acts by the character, independently
of which nonzero left integral is chosen as a generator.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory
set_option backward.isDefEq.respectTransparency false

universe u v
variable {k : Type u} {H : Type v} [Field k] [Ring H] [Algebra k H]

section Character
variable (ε : H →ₐ[k] k) (h : Module.finrank k (leftIntegrals ε) = 1)

include h in
/-- Right multiplication by every element acts by a scalar on the left
integral line, and the resulting scalar is multiplicative. -/
theorem exists_integralCharacter :
    ∃ α : H →ₐ[k] k, ∀ I ∈ leftIntegrals ε, ∀ x : H, I * x = α x • I := by
  obtain ⟨t, nt, span⟩ := finrank_eq_one_iff'.mp h
  have nz : t.val ≠ 0 := fun z => nt (Subtype.ext z)
  have right (x : H) : ∃ a : k, a • t.val = t.val * x := by
    obtain ⟨a, ha⟩ := span ⟨t.val * x, mul_mem_leftIntegrals ε t.property x⟩
    exact ⟨a, congrArg Subtype.val ha⟩
  choose a ha using right
  have cancel {r s : k} (e : r • t.val = s • t.val) : r = s := smul_left_injective k nz e
  let α : H →ₐ[k] k :=
    { toFun := a
      map_zero' := cancel (by rw [ha, mul_zero, zero_smul])
      map_one' := cancel (by rw [ha, mul_one, one_smul])
      map_add' := fun x y => cancel (by rw [ha, add_smul, ha, ha, mul_add])
      map_mul' := fun x y => cancel (by
        rw [ha, mul_smul, ha, ← mul_assoc, ← ha x, smul_mul_assoc])
      commutes' := fun r => cancel (by
        rw [ha, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
        rfl) }
  refine ⟨α, fun I hI x => ?_⟩
  obtain ⟨c, hc⟩ := span ⟨I, hI⟩
  have hc' : c • t.val = I := congrArg Subtype.val hc
  rw [← hc', smul_mul_assoc, ← ha, smul_comm]
  rfl

/-- The distinguished character associated to a one-dimensional space of left integrals. -/
def integralCharacter : H →ₐ[k] k := (exists_integralCharacter ε h).choose

/-- EGNO's convention is right multiplication on a *left* integral. -/
theorem mul_eq_integralCharacter_smul (I : H) (hI : I ∈ leftIntegrals ε) (x : H) :
    I * x = integralCharacter ε h x • I :=
  (exists_integralCharacter ε h).choose_spec I hI x

/-- The value of the character is determined by its action on any nonzero integral. -/
theorem integralCharacter_eq_iff {I : H} (hI : I ∈ leftIntegrals ε) (nz : I ≠ 0)
    (α : H →ₐ[k] k) :
    integralCharacter ε h = α ↔ ∀ x : H, I * x = α x • I := by
  constructor
  · rintro rfl
    exact mul_eq_integralCharacter_smul ε h I hI
  · intro ha
    ext x
    exact smul_left_injective k nz ((mul_eq_integralCharacter_smul ε h I hI x).symm.trans (ha x))

end Character

namespace FiniteModuleRep

/-- The one-dimensional representation with character α. -/
def ofCharacter (α : H →ₐ[k] k) : FiniteModuleRep k H where
  V := ModuleCat.of k k
  finite := inferInstanceAs (FiniteDimensional k k)
  ρ := (Algebra.ofId k (Module.End k k)).comp α

@[simp] theorem ofCharacter_ρ_apply (α : H →ₐ[k] k) (a : H) (r : k) :
    (ofCharacter α).ρ a r = α a * r := rfl

instance simple_ofCharacter (α : H →ₐ[k] k) : Simple (ofCharacter α) := by
  have : Simple ((forget k H).obj (ofCharacter α)) := inferInstanceAs (Simple (ModuleCat.of k k))
  exact (forget k H).simple_of_simple_obj _

/-- Isomorphism of character representations is equality of characters. -/
theorem ofCharacter_iso_iff (α β : H →ₐ[k] k) :
    Nonempty (ofCharacter α ≅ ofCharacter β) ↔ α = β := by
  refine ⟨?_, fun h => ⟨eqToIso (congrArg ofCharacter h)⟩⟩
  rintro ⟨i⟩
  let u : k ≃ₗ[k] k := ((forget k H).mapIso i).toLinearEquiv
  have nz : u 1 ≠ 0 := fun z => one_ne_zero (u.injective (z.trans (map_zero u).symm))
  ext x
  refine mul_right_cancel₀ nz ?_
  change α x • u 1 = β x * u 1
  rw [← map_smul]
  exact i.hom.comm x (1 : k)

end FiniteModuleRep

end CatLib
