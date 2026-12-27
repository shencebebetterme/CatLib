/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 11:09:54 +08:00
-/
module

import CatLib.FusionCategory.Indicators.GeneralizedExponent

/-! # Uniformity of the signed indicator theorem -/

open CategoryTheory MonoidalCategory CatLib CatLib.FusionCenter IntermediateField
open scoped Classical ComplexConjugate IntermediateField
attribute [local instance] centerRigid

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "r" => ribbonCenterOfSpherical ℂ p hs
local notation "ν" => signedIndicator p r (centerBraidingTwist_induced p)

-- The center needs no additional semisimplicity or modularity assumption.
example (Z : Center C) (V : C) (m l : ℤ) : conj (ν Z V m l) = ν Z V m (-l) := by
  let := fusionCategory_center ℂ C
  let : Finite (SimpleClass (Center C)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Center C))
  exact signedIndicator_conj p r (centerBraidingTwist_induced p) hs Z V m l

example (Z : Center C) (V : C) : ν Z V 0 0 =
    (Module.finrank ℂ (Z.1 ⟶ 𝟙_ C) : ℂ) := signedIndicator_zero_zero p r _ Z V

variable [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
local notation "N" => frobeniusSchurExponent p hs
local notation "ζ" => Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))

example (i : SimpleClass (Center C)) (V : C) (n : ℕ) (l : ℤ) :
    generalizedIndicator p r (centerBraidingTwist_induced p) i V n l ∈
      Algebra.adjoin ℤ ({ζ} : Set ℂ) :=
  (generalizedIndicators_at_exponent p hs).1 i.rep V ((n+1:ℕ):ℤ) l

-- A single automorphism handles every admissible pair, including the zero degree.
example (a : ℤ) (ha : IsCoprime a (N : ℤ)) :
    ∃ σ : ℚ⟮ζ⟯ ≃ₐ[ℚ] ℚ⟮ζ⟯, ∀ (Z : Center C) (V : C) (m l : ℤ), IsCoprime a m →
      ∃ x : ℚ⟮ζ⟯, (x : ℂ) = ν Z V m l ∧ (σ x : ℂ) = ν Z V m (a*l) := by
  obtain ⟨σ,_,action⟩ := (generalizedIndicators_at_exponent p hs).2 a ha
  exact ⟨σ,action⟩

#print axioms generalizedIndicators_at_exponent
