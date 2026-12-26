/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Other.Proofs.Lemmas.Category.DoubleDual
public import Canon.Other.Proofs.Lemmas.Category.Pivotal

@[expose] public section
/-! # The pairings given by the quantum traces -/

open CategoryTheory MonoidalCategory ExactPairing Limits

namespace Canon

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

section Additive

variable [Preadditive C] [MonoidalPreadditive C] {X Y : C}

theorem rightAdjointMate_add (f g : X ⟶ Y) : (f + g)ᘁ = fᘁ + gᘁ := by
  simp [rightAdjointMate]

variable {k : Type w} [Semiring k] [Linear k C] [MonoidalLinear k C]

theorem leftQuantumTrace_add (a b : X ⟶ (Xᘁ)ᘁ) :
    leftQuantumTrace (a + b) = leftQuantumTrace a + leftQuantumTrace b := by
  simp [leftQuantumTrace]

theorem leftQuantumTrace_smul (c : k) (a : X ⟶ (Xᘁ)ᘁ) :
    leftQuantumTrace (c • a) = c • leftQuantumTrace a := by
  simp [leftQuantumTrace]

theorem rightQuantumTrace_add (a b : (Xᘁ)ᘁ ⟶ X) :
    rightQuantumTrace (a + b) = rightQuantumTrace a + rightQuantumTrace b := by
  simp [rightQuantumTrace]

theorem rightQuantumTrace_smul (c : k) (a : (Xᘁ)ᘁ ⟶ X) :
    rightQuantumTrace (c • a) = c • rightQuantumTrace a := by
  simp [rightQuantumTrace]

end Additive

end Canon
