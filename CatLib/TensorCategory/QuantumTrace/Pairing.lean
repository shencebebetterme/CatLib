/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.DoubleDual
public import CatLib.TensorCategory.Pivotal.Spherical.Families

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open CatLib
/-! # The pairings given by the quantum traces -/

open CategoryTheory MonoidalCategory ExactPairing Limits

namespace CatLib.FusionCategory

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

section Additive

variable [Preadditive C] [MonoidalPreadditive C] {X Y : C}

theorem rightAdjointMate_add (f g : X ⟶ Y) : (f + g)ᘁ = fᘁ + gᘁ := by
  simp [rightAdjointMate]

variable {k : Type w} [Semiring k] [Linear k C] [MonoidalLinear k C]

theorem leftQuantumTrace_add (a b : X ⟶ (Xᘁ)ᘁ) :
    quantumTraceToDoubleDual (a + b) = quantumTraceToDoubleDual a + quantumTraceToDoubleDual b := by
  simp [quantumTraceToDoubleDual, leftQuantumTrace]

theorem leftQuantumTrace_smul (c : k) (a : X ⟶ (Xᘁ)ᘁ) :
    quantumTraceToDoubleDual (c • a) = c • quantumTraceToDoubleDual a := by
  simp [quantumTraceToDoubleDual, leftQuantumTrace]

theorem rightQuantumTrace_add (a b : (Xᘁ)ᘁ ⟶ X) :
    inverseQuantumTrace (a + b) = inverseQuantumTrace a + inverseQuantumTrace b := by
  simp [inverseQuantumTrace]

theorem rightQuantumTrace_smul (c : k) (a : (Xᘁ)ᘁ ⟶ X) :
    inverseQuantumTrace (c • a) = c • inverseQuantumTrace a := by
  simp [inverseQuantumTrace]

end Additive

end CatLib.FusionCategory
