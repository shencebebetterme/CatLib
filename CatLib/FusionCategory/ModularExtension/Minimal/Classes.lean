/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.FusionCategory.ModularExtension.Minimal.Product

@[expose] public section
/-! # The classes of minimal extensions of super vector spaces -/

namespace CatLib.TensorCategory

open CategoryTheory Sixteen

namespace MinimalExtension

variable (E : MinimalExtension (SVec ℂ))

/-- The braiding invariant of a minimal extension of `sVec`, as a sixteenth root of unity. -/
noncomputable def invariantRoot : rootsOfUnity 16 ℂ :=
  rootsOfUnity.mkOfPowEq E.isMinimalExtension.exists_isInvariant.choose
    (E.isMinimalExtension.pow_sixteen_of_isInvariant
      E.isMinimalExtension.exists_isInvariant.choose_spec)

/-- The invariant root is a braiding invariant of the extension. -/
theorem isInvariant_invariantRoot : IsInvariant E.ι ((E.invariantRoot : ℂˣ) : ℂ) :=
  E.isMinimalExtension.exists_isInvariant.choose_spec

variable {E}

/-- A braiding invariant of the extension is the invariant root. -/
theorem invariantRoot_eq {ξ : rootsOfUnity 16 ℂ} (h : IsInvariant E.ι ((ξ : ℂˣ) : ℂ)) :
    E.invariantRoot = ξ :=
  Subtype.ext (Units.ext (E.isMinimalExtension.isInvariant_unique E.isInvariant_invariantRoot h))

/-- Equivalent minimal extensions of `sVec` have the same invariant root. -/
theorem invariantRoot_congr {E' : MinimalExtension (SVec ℂ)}
    (h : LinearBraidedEquivalence.Over ℂ E.ι E'.ι) : E.invariantRoot = E'.invariantRoot :=
  (invariantRoot_eq (E.isInvariant_invariantRoot.of_isEquivalentExtension h)).symm

variable (E)

/-- The invariant root as a function of classes separates them and takes every value. -/
theorem bijective_invariantRoot :
    Function.Bijective (Quotient.lift (s := setoid (SVec ℂ)) (fun E : MinimalExtension (SVec ℂ) => E.invariantRoot)
      fun _ _ => invariantRoot_congr) := by
  constructor
  · intro x y h
    induction x using Quotient.ind with | _ E₁ => ?_
    induction y using Quotient.ind with | _ E₂ => ?_
    have h' : E₁.invariantRoot = E₂.invariantRoot := h
    exact Quotient.sound (HasType.isEquivalentExtension E₁.isMinimalExtension E₂.isMinimalExtension
      (E₁.isMinimalExtension.hasType E₁.isInvariant_invariantRoot)
      (E₂.isMinimalExtension.hasType (h' ▸ E₂.isInvariant_invariantRoot)))
  · intro ζ
    have hζ : ((ζ : ℂˣ) : ℂ) ^ 16 = 1 := by
      rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity 16 (ζ : ℂˣ)).1 ζ.2, Units.val_one]
    letI := (std ⟨_, hζ⟩).braided
    exact ⟨Quotient.mk _ (ofFunctor (std ⟨_, hζ⟩).ι (std ⟨_, hζ⟩).isMinimalExtension),
      invariantRoot_eq (hasType_std ⟨_, hζ⟩).isInvariant⟩

/-- The invariant root as a bijection from the classes onto the sixteenth roots of unity. -/
noncomputable def classEquiv : MinimalMext (SVec ℂ) ≃ rootsOfUnity 16 ℂ :=
  Equiv.ofBijective _ bijective_invariantRoot

/-- There are sixteen classes of minimal extensions of `sVec`. -/
theorem card_minimalMext_sVec : Nat.card (MinimalMext (SVec ℂ)) = 16 := by
  rw [Nat.card_congr classEquiv, Complex.card_rootsOfUnity 16]

end MinimalExtension

end CatLib.TensorCategory
