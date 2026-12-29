/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 13:04:33 +08:00
-/
module

import CatLib.Models.SlTwo.QuantumRibbon

/-! # The scoped ribbon structure on the positive-level tilting quotient -/

noncomputable section
open CatLib CategoryTheory CatLib.QuantumSL2 CatLib.QuantumSL2.Weyl
open scoped CatLib.QuantumSL2.Weyl.Principal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable (ℓ : ℕ) [NeZero ℓ]
local notation "Q" => Tilting.Quotient (principal ℓ)
local notation "R" => RibbonCategory.ribbon (C := Q)

example : ModularFusionCategory ℂ Q := inferInstance

example (i : SlTwo.Weight ℓ) :
    (R).θ.hom.app (simpleObject (principal_primitive ℓ) i) =
      Complex.exp (Real.pi * Complex.I * ((i.val : ℂ) * ((i.val : ℂ) + 2)) /
        (2 * ((ℓ : ℂ) + 2))) • 𝟙 _ :=
  Principal.twist_simpleObject ℓ i

example {A : Q} [MonObj A] (ha : IsConnectedEtaleAlgebraObject ℂ A) :
    (R).θ.hom.app A = 𝟙 A :=
  Principal.twist_etale ℓ ha

example : (RibbonCategory.ribbon (C := Tilting.Quotient (principal 28))).θ.hom.app
    Principal.E8.algebra.X = 𝟙 Principal.E8.algebra.X :=
  Principal.E8.twist

#print axioms Principal.ribbon_equivalent
#print axioms Principal.isModular
#print axioms Principal.positive
#print axioms Principal.twist_simpleObject
#print axioms Principal.twist_etale
#print axioms Principal.E8.twist
