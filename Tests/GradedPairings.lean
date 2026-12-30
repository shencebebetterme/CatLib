/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:38:19 +08:00
-/
module

import CatLib.FusionRing.Grading.CharacterDimension
import CatLib.FusionRing.Grading.IndexTwoGrading

/-! # Ordered character pairings in a graded based ring -/

open CatLib
noncomputable section
variable {ι A G : Type*} [Ring A] [Fintype ι] [Group G]
    (B : BasedRingData ι A) (γ : B.toPositiveBasis.Grading G)

-- The intertwining identity does not require a commutative target,
-- division by a character value or a faithful grading.
example {R : Type*} [Ring R] (χ ψ : A →+* R) (a : ι) (g : G) :
    let w := B.componentPairing γ (fun i => χ (B.basis i)) (fun i => ψ (B.basis i))
    χ (B.basis a) * w g = w (γ.degree a * g) * ψ (B.basis a) :=
  B.componentPairing_translate γ _ _ (fun i j => (B.character_mul_basis χ i j).symm)
    (fun i j => (B.character_mul_basis ψ i j).symm) a g

-- Difference on just one neutral basis element suffices on every component.
example {k : Type*} [Field k] (χ ψ : A →+* k) (a : ι) (ha : γ.degree a = 1)
    (hne : χ (B.basis a) ≠ ψ (B.basis a)) (g : G) :
    B.componentPairing γ (fun i => χ (B.basis i)) (fun i => ψ (B.basis i)) g = 0 :=
  B.component_character_orthogonality γ χ ψ a ha hne g

#print axioms BasedRingData.character_mul_basis
#print axioms BasedRingData.componentPairing_translate
#print axioms BasedRingData.componentCharacterWeight_translate
#print axioms BasedRingData.component_character_orthogonality
#print axioms BasedRingData.character_orthogonality
#print axioms BasedRingData.characterWeight_eq_card_mul_neutral
#print axioms BasedRingData.componentFPDim_eq_characterWeight
#print axioms BasedRingData.componentFPDim_translate
#print axioms BasedRingData.globalFPDim_eq_card_mul_neutral
