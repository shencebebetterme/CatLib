/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:53:20 +08:00
-/
module

import CatLib.Models.SlTwo.QuantumExtensions

/-! # Extension ranks and the level twenty-eight algebra in the tilting quotient -/

noncomputable section
open CatLib CategoryTheory CatLib.QuantumSL2 CatLib.QuantumSL2.Weyl
open scoped CatLib.QuantumSL2.Weyl.Principal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

example (ℓ : ℕ) [NeZero ℓ] :
    CondensableAlgebraClass ℂ (Tilting.Quotient (principal ℓ)) ≃
      {r : ℕ // r = ℓ + 1 ∨ (4 ≤ ℓ ∧ 4 ∣ ℓ ∧ r = ℓ / 2 + 2) ∨
        (ℓ = 10 ∧ r = 6) ∨ (ℓ = 28 ∧ r = 8)} :=
  Principal.extensionClassesEquiv ℓ

example : (Principal.extensionClassesEquiv 28
    (CondensableAlgebraClass.of Principal.E8.etale)).val = 8 := by
  rw [Principal.extensionClassesEquiv_of, Principal.E8.rank]

example (A : Mon (Tilting.Quotient (principal 28)))
    (h : IsConnectedEtaleAlgebraObject ℂ A.X) :
    Nonempty (A ≅ Principal.E8.algebra) ↔ Nat.card (SimpleClass (RightModules A.X)) = 8 := by
  rw [Principal.mon_iso_iff_module_rank 28 h Principal.E8.etale, Principal.E8.rank]

#print axioms LinearBraidedEquivalence.condensableClasses
#print axioms Principal.extensionClassesEquiv_of
#print axioms Principal.extension_classifiedBy_rank
#print axioms Principal.E8.etale
#print axioms Principal.E8.rank
#print axioms Principal.E8.mult
